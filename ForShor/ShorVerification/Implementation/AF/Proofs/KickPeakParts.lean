import ForShor.ShorVerification.Submission.ShaveKickCert
import ForShor.ShorVerification.Implementation.QubitCount.Proofs.AFReferenceBoard
import ForShor.Extensions.HRSHybrid.Proofs.ShaveCoherentPeak
import ForShor.ShorVerification.Implementation.AF.Proofs.KickBridge

/-!
# Kick-form qubit peaks, product level: proved (P-AF17r2 run 1, completed by hand; lane K)

`sf_runs/P-AF17r2/run1/lean/nodes/{NA,NB,NC}.lean` merged (first definition wins); the run's open gadget-name
nodes N2a/N2b (site and register kick: every gate names the kicked qubit/register, the catalyst and the carries, or
`0` for an out-of-range `qAt`) are proved here by hand (`lk_*`, from `Kick.siteKickOps`/`rowOps`/`regKickOps`). The
run's other open nodes (N5a, N5b, false as written, and the `usingOps`/`siteOps` variants N5c/N6) are not used by
these theorems and are dropped (`KickPeakNodes.lean` states the variants the board peaks need). No `sorry`.

* `AF.pp_kick_peak : KickLower.PPKickPeakStmt` (`thm:pp`);
* `AF.pp_kick_peak2048 : KickCert.PPKick2048Stmt` (`thm:pp2048`).
-/

namespace Shor
namespace SF17

open AF AF.KickForm AF.KickLower AF.KickCert AF.KickBoards IR.HRSHybrid.ShaveKick IR.HRSHybrid Hybrid QubitCount AF.KRec

/-! ## Helper predicates (over existing objects) -/

/-- The qubits a `Kick.KG` atom names. -/
def sf_kgNames : Kick.KG → List ℕ
  | .cnot c t => [c, t]
  | .tof a b t => [a, b, t]
  | .x q => [q]
  | .z q => [q]
  | .cz a b => [a, b]
  | .ph q _ => [q]

/-- A kick op is a (site or register) kick. -/
def sf_isKick : KOp → Prop
  | .kick .. => True
  | .kreg .. => True
  | _ => False

/-- Support condition used by the opsLow fold: `cnot`/`tof` atoms stay in `L`; kicks (whose gadget runs in the
`car` window) stay in `L ∪ car`. -/
def sf_Supp (r : Realisation) (L : Finset ℕ) (car : Reg) (o : KOp) : Prop :=
  match o with
  | .kick .. => (lowPrim r o).usedQubits ⊆ L ∪ regQubitSet car
  | .kreg .. => (lowPrim r o).usedQubits ⊆ L ∪ regQubitSet car
  | _ => (lowPrim r o).usedQubits ⊆ L

/-- The qubits a stream over operands `X`, `Z` (control `ctrl`, configuration transient `cfg.t`) may name. -/
def sf_XZA (ctrl : Option ℕ) (cfg : Cfg) (X Z : Reg) : List ℕ :=
  X.qubits ++ Z.qubits ++ (match ctrl with | none => [] | some c => [c, cfg.t])

/-- N5 `Names`: every op names only operand / control / transient qubits; a register kick is on a duplicate-free
partner lying inside ONE operand (sidedness); a child lies inside the operands. -/
def sf_Names (ctrl : Option ℕ) (cfg : Cfg) (X Z : Reg) : KOp → Prop
  | .cnot c t => c ∈ sf_XZA ctrl cfg X Z ∧ t ∈ sf_XZA ctrl cfg X Z
  | .tof a b t => a ∈ sf_XZA ctrl cfg X Z ∧ b ∈ sf_XZA ctrl cfg X Z ∧ t ∈ sf_XZA ctrl cfg X Z
  | .kick q _ => q ∈ sf_XZA ctrl cfg X Z
  | .kreg Q _ _ => Q.Nodup ∧ ((∀ q ∈ Q, q ∈ X.qubits) ∨ (∀ q ∈ Q, q ∈ Z.qubits))
  | .child _ X' Z' => (∀ q ∈ X'.qubits, q ∈ X.qubits) ∧ (∀ q ∈ Z'.qubits, q ∈ Z.qubits)
  | .cchild _ _ X' Z' => (∀ q ∈ X'.qubits, q ∈ X.qubits) ∧ (∀ q ∈ Z'.qubits, q ∈ Z.qubits)

/-- Event-level version of `sf_Names` (5a). -/
def sf_EvNames (ctrl : Option ℕ) (cfg : Cfg) (X Z : Reg) : Ev → Prop
  | .op (.cnot c t) => c ∈ sf_XZA ctrl cfg X Z ∧ t ∈ sf_XZA ctrl cfg X Z
  | .op (.tof a b t) => a ∈ sf_XZA ctrl cfg X Z ∧ b ∈ sf_XZA ctrl cfg X Z ∧ t ∈ sf_XZA ctrl cfg X Z
  | .op (.tap _ a b) => a ∈ sf_XZA ctrl cfg X Z ∧ b ∈ sf_XZA ctrl cfg X Z
  | .op (.ctap _ c a b) => c ∈ sf_XZA ctrl cfg X Z ∧ a ∈ sf_XZA ctrl cfg X Z ∧ b ∈ sf_XZA ctrl cfg X Z
  | .op (.child _ _ X' Z') => (∀ q ∈ X'.qubits, q ∈ X.qubits) ∧ (∀ q ∈ Z'.qubits, q ∈ Z.qubits)
  | .op (.cchild _ _ _ X' Z') => (∀ q ∈ X'.qubits, q ∈ X.qubits) ∧ (∀ q ∈ Z'.qubits, q ∈ Z.qubits)
  | .blk b regs => b ∈ sf_XZA ctrl cfg X Z ∧
      ∀ R ∈ regs, R.1.Nodup ∧ ((∀ q ∈ R.1, q ∈ X.qubits) ∨ (∀ q ∈ R.1, q ∈ Z.qubits))
  | .fl => True

/-- `Hybrid.WalkFact` at the scratch charge of the negation method `m`, restated for readability. -/
abbrev sf_WF (m : NegationMethod) (L : Finset ℕ) (g : LowGate) (e : ℕ) : Prop :=
  Hybrid.WalkFact (scratchFor m) L g e


/-! ## N4' / N7 (refiner form): forward walk of the gadget fold, split support -/

/-- The body of a gadget site kick (the gate inside the `car` window of `lowKick (.gadget p lay)`). -/
def sf_kickBody (p : KParams) (lay : KLayout) (q : ℕ) (θ : ℚ) : LowGate :=
  Kick.lower p.W (Kick.siteKickOps q (Kick.kConst (θ / 2) p.W 0) p.W (qAt lay.cat.qubits)
    (fun i => qAt lay.car.qubits (i - 1)))

/-- The body of a gadget register kick. -/
def sf_kregBody (p : KParams) (lay : KLayout) (Q : List ℕ) (s : Bool) (coef : ℚ) : LowGate :=
  Kick.lower p.W (Kick.regKickOps Q s (Kick.rowsOfK (Kick.kConst (coef / 2) p.W (p.G Q.length s)) p.W
    (p.G Q.length s)) p.W (p.G Q.length s) (qAt lay.cat.qubits) (fun i => qAt lay.car.qubits (i - 1)))

theorem sf_lowKick_gadget (p : KParams) (lay : KLayout) (q : ℕ) (θ : ℚ) :
    lowKick (.gadget p lay) q θ = inWindow lay.car (sf_kickBody p lay q θ) := rfl

theorem sf_lowKreg_gadget (p : KParams) (lay : KLayout) (Q : List ℕ) (s : Bool) (c : ℚ) :
    lowKreg (.gadget p lay) Q s c = inWindow lay.car (sf_kregBody p lay Q s c) := rfl

/-- N7's `GadgetSupp`: cnot/tof name only `L`; gadget bodies name only `L ∪ car` (they run in the car window). -/
def sf_GadgetSupp (p : KParams) (lay : KLayout) (L : Finset ℕ) : KOp → Prop
  | .cnot c t => c ∈ L ∧ t ∈ L
  | .tof a b t => a ∈ L ∧ b ∈ L ∧ t ∈ L
  | .kick q θ => (sf_kickBody p lay q θ).usedQubits ⊆ L ∪ regQubitSet lay.car
  | .kreg Q s c => (sf_kregBody p lay Q s c).usedQubits ⊆ L ∪ regQubitSet lay.car
  | _ => True

def sf_OpsSupp (p : KParams) (lay : KLayout) (L : Finset ℕ) (ops : List KOp) : Prop :=
  ∀ o ∈ ops, sf_GadgetSupp p lay L o



/-! ## Forward-walk helpers -/

theorem sf_KG_low_primOnly (W : ℕ) (g : Kick.KG) : (g.low W).primOnly = true := by
  cases g <;> simp [Kick.KG.low, LowGate.CPhase, LowGate.primOnly]
  all_goals (split_ifs <;> simp [LowGate.primOnly])

theorem sf_sequence_primOnly (l : List LowGate) (h : ∀ g ∈ l, g.primOnly = true) :
    (LowGate.sequence l).primOnly = true := by
  induction l with
  | nil => simp [LowGate.sequence, LowGate.primOnly]
  | cons g gs ih =>
    simp only [LowGate.sequence, LowGate.primOnly, Bool.and_eq_true]
    exact ⟨h g (by simp), ih (fun x hx => h x (by simp [hx]))⟩

theorem sf_lower_primOnly (W : ℕ) (ops : List Kick.KG) : (Kick.lower W ops).primOnly = true := by
  unfold Kick.lower
  apply sf_sequence_primOnly
  intro g hg
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hg
  exact sf_KG_low_primOnly W a

theorem sf_allocBits_window (R : Reg) : allocBits (windowReg R) R.width = regQubitSet R := by
  simp [allocBits, windowReg, ExtReg.withReserve, ExtReg.newBits, Reg.take, regQubitSet, Reg.width]

theorem sf_window_fwd (m : NegationMethod) (R : Reg) (hR : 0 < R.width) (L : Finset ℕ)
    (hd : _root_.Disjoint (regQubitSet R) L) (G : LowGate) (hG : G.primOnly = true)
    (hsub : G.usedQubits ⊆ L ∪ regQubitSet R) :
    after (inWindow R G) true L = L ∧ peak (scratchFor m) (inWindow R G) true L = L.card + R.width := by
  rw [inWindow, ite_eq_right (Nat.pos_iff_ne_zero.mp hR)]
  have hB := sf_allocBits_window R
  have hcard : (L ∪ regQubitSet R).card = L.card + R.width := by
    rw [Finset.card_union_of_disjoint hd.symm, card_regQubitSet]; rfl
  have haft : after G true (L ∪ regQubitSet R) = L ∪ regQubitSet R := by
    rw [QubitCount.after_primOnly G hG]; exact Finset.union_eq_left.mpr hsub
  have hpk : peak (scratchFor m) G true (L ∪ regQubitSet R) = L.card + R.width := by
    rw [QubitCount.peak_primOnly _ (fun g h => scratchFor_primOnly m g h) G hG,
      Finset.union_eq_left.mpr hsub, hcard]
  have hdealloc : move (!true) (regQubitSet R) (L ∪ regQubitSet R) = L := by
    simp [move]; exact Finset.union_sdiff_cancel_right hd.symm
  have hext : move true (regQubitSet R) L = L ∪ regQubitSet R := by simp [move]
  constructor
  · simp only [after, hB, hext, haft, hdealloc]
  · simp only [peak, after, hB, hext, haft, hdealloc, hpk]
    have h1 : L.card ≤ L.card + R.width := by omega
    rw [hcard]
    simp [h1]

theorem sf_prim_fwd (m : NegationMethod) (g : LowGate) (hg : g.primOnly = true) (L : Finset ℕ)
    (hsub : g.usedQubits ⊆ L) :
    after g true L = L ∧ peak (scratchFor m) g true L = L.card := by
  constructor
  · rw [QubitCount.after_primOnly g hg]; exact Finset.union_eq_left.mpr hsub
  · rw [QubitCount.peak_primOnly _ (fun g h => scratchFor_primOnly m g h) g hg,
      Finset.union_eq_left.mpr hsub]

theorem sf_seq_fwd (anc : LowGate → ℕ) (L : Finset ℕ) (E : ℕ) : ∀ gs : List LowGate,
    (∀ g ∈ gs, after g true L = L ∧ peak anc g true L ≤ L.card + E) →
    after (LowGate.sequence gs) true L = L ∧ peak anc (LowGate.sequence gs) true L ≤ L.card + E
  | [], _ => by simp [LowGate.sequence, after, peak]
  | g :: gs, h => by
    have h1 := h g (by simp)
    have h2 := sf_seq_fwd anc L E gs (fun x hx => h x (by simp [hx]))
    simp only [LowGate.sequence, after, peak, h1.1]
    exact ⟨h2.1, max_le h1.2 h2.2⟩

theorem sf_le_peak_seq (anc : LowGate → ℕ) (L : Finset ℕ) : ∀ gs : List LowGate,
    (∀ g ∈ gs, after g true L = L) → ∀ g ∈ gs, peak anc g true L ≤ peak anc (LowGate.sequence gs) true L
  | [], _, g, hg => by simp at hg
  | g' :: gs, h, g, hg => by
    have h1 := h g' (by simp)
    simp only [LowGate.sequence, peak, h1]
    rcases List.mem_cons.mp hg with rfl | hg
    · exact le_max_left _ _
    · exact le_trans (sf_le_peak_seq anc L gs (fun x hx => h x (by simp [hx])) g hg) (le_max_right _ _)

theorem sf_lowPrim_fwd (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ)
    (hw : 0 < lay.car.width) (hd : _root_.Disjoint (regQubitSet lay.car) L) (o : KOp)
    (ho : sf_GadgetSupp p lay L o) :
    after (lowPrim (.gadget p lay) o) true L = L ∧
    peak (scratchFor m) (lowPrim (.gadget p lay) o) true L ≤ L.card + lay.car.width ∧
    (sf_isKick o → peak (scratchFor m) (lowPrim (.gadget p lay) o) true L = L.card + lay.car.width) := by
  cases o with
  | cnot c t =>
    obtain ⟨h1, h2⟩ := sf_prim_fwd m (LowGate.CNOT c t) rfl L
      (by intro x hx; simp [LowGate.usedQubits] at hx; rcases hx with rfl | rfl; exacts [ho.1, ho.2])
    exact ⟨h1, by simp only [lowPrim, h2]; omega, fun h => h.elim⟩
  | tof a b t =>
    obtain ⟨h1, h2⟩ := sf_prim_fwd m (LowGate.Toffoli a b t) rfl L
      (by intro x hx; simp [LowGate.usedQubits] at hx; rcases hx with rfl | rfl | rfl; exacts [ho.1, ho.2.1, ho.2.2])
    exact ⟨h1, by simp only [lowPrim, h2]; omega, fun h => h.elim⟩
  | kick q θ =>
    obtain ⟨h1, h2⟩ := sf_window_fwd m lay.car hw L hd (sf_kickBody p lay q θ) (sf_lower_primOnly _ _) ho
    have e : lowPrim (.gadget p lay) (.kick q θ) = inWindow lay.car (sf_kickBody p lay q θ) := rfl
    rw [e]; exact ⟨h1, h2.le, fun _ => h2⟩
  | kreg Q s c =>
    obtain ⟨h1, h2⟩ := sf_window_fwd m lay.car hw L hd (sf_kregBody p lay Q s c) (sf_lower_primOnly _ _) ho
    have e : lowPrim (.gadget p lay) (.kreg Q s c) = inWindow lay.car (sf_kregBody p lay Q s c) := rfl
    rw [e]; exact ⟨h1, h2.le, fun _ => h2⟩
  | child a X Z => exact ⟨rfl, by simp [lowPrim, peak], fun h => h.elim⟩
  | cchild a b X Z => exact ⟨rfl, by simp [lowPrim, peak], fun h => h.elim⟩


/-! ## Generic primitive-only walk facts -/

theorem sf_used_sequence_subset (S : Finset ℕ) : ∀ l : List LowGate, (∀ g ∈ l, g.usedQubits ⊆ S) →
    (LowGate.sequence l).usedQubits ⊆ S
  | [], _ => by simp [LowGate.sequence, LowGate.usedQubits]
  | g :: gs, h => by
    simp only [LowGate.sequence, LowGate.usedQubits]
    exact Finset.union_subset (h g (by simp)) (sf_used_sequence_subset S gs (fun x hx => h x (by simp [hx])))

theorem sf_primOnly_wf : ∀ (g : LowGate), g.primOnly = true → ∀ (d : Bool) (L : Finset ℕ),
    g.usedQubits ⊆ L → WellFormed g d L
  | .id, _, _, _, _ => trivial
  | .seq U V, h, d, L, hs => by
    simp only [LowGate.primOnly, Bool.and_eq_true] at h
    simp only [LowGate.usedQubits, Finset.union_subset_iff] at hs
    cases d
    · refine ⟨sf_primOnly_wf V h.2 false L hs.2, sf_primOnly_wf U h.1 false _ ?_⟩
      rw [QubitCount.after_primOnly V h.2]; exact hs.1.trans Finset.subset_union_left
    · refine ⟨sf_primOnly_wf U h.1 true L hs.1, sf_primOnly_wf V h.2 true _ ?_⟩
      rw [QubitCount.after_primOnly U h.1]; exact hs.2.trans Finset.subset_union_left
  | .adj U, h, d, L, hs => by
    simp only [LowGate.primOnly] at h
    simp only [LowGate.usedQubits] at hs
    exact sf_primOnly_wf U h (!d) L hs
  | .H _, _, _, _, hs => hs
  | .X _, _, _, _, hs => hs
  | .Phase _ _, _, _, _, hs => hs
  | .CNOT _ _, _, _, _, hs => hs
  | .Toffoli _ _ _, _, _, _, hs => hs
  | .RadixReverse _ _, _, _, _, hs => hs
  | .ShiftL _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .ShiftR _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .Negate _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .AddScaled _ _ _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .zeroExtend _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .signExtend _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .zeroDealloc _ _, h, _, _, _ => by simp [LowGate.primOnly] at h
  | .signDealloc _ _, h, _, _, _ => by simp [LowGate.primOnly] at h

theorem sf_primOnly_walk (m : NegationMethod) (g : LowGate) (hg : g.primOnly = true) (S : Finset ℕ)
    (hs : g.usedQubits ⊆ S) : sf_WF m S g 0 :=
  Hybrid.WalkFact.of_forward (by rw [QubitCount.after_primOnly g hg]; exact Finset.union_eq_left.mpr hs)
    (by rw [QubitCount.peak_primOnly _ (fun g h => scratchFor_primOnly m g h) g hg,
          Finset.union_eq_left.mpr hs]; rfl)
    (sf_primOnly_wf g hg true S hs)

/-! ## N1 -/

theorem sf_N1_atom (m : NegationMethod) (W : ℕ) (g : Kick.KG) (L : Finset ℕ)
    (h : ∀ q ∈ sf_kgNames g, q ∈ L) : sf_WF m L (g.low W) 0 := by
  cases g with
  | cnot c t => exact Hybrid.WalkFact.CNOT m (h c (by simp [sf_kgNames])) (h t (by simp [sf_kgNames]))
  | tof a b t =>
    exact Hybrid.WalkFact.Toffoli m (h a (by simp [sf_kgNames])) (h b (by simp [sf_kgNames]))
      (h t (by simp [sf_kgNames]))
  | x q => exact Hybrid.WalkFact.X m (h q (by simp [sf_kgNames]))
  | z q => exact Hybrid.WalkFact.Phase m _ (h q (by simp [sf_kgNames]))
  | cz a b => exact Hybrid.cphase_fact m 1 (h a (by simp [sf_kgNames])) (h b (by simp [sf_kgNames]))
  | ph q n => exact Hybrid.WalkFact.Phase m _ (h q (by simp [sf_kgNames]))

theorem sf_N1_lower (m : NegationMethod) (W : ℕ) (ops : List Kick.KG) (L : Finset ℕ)
    (h : ∀ g ∈ ops, ∀ q ∈ sf_kgNames g, q ∈ L) : sf_WF m L (Kick.lower W ops) 0 := by
  unfold Kick.lower
  apply Hybrid.sequence_fact
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact sf_N1_atom m W a L (h a ha)

/-! ## N3 -/

theorem sf_N3_zero (R : Reg) (hR : R.width = 0) (g : LowGate) : inWindow R g = g := by
  simp [inWindow, hR]

theorem sf_N3_allocBits (R : Reg) : allocBits (windowReg R) R.width = regQubitSet R :=
  sf_allocBits_window R

theorem sf_N3_window (m : NegationMethod) (R : Reg) (hR : 0 < R.width) {L : Finset ℕ}
    (hd : _root_.Disjoint (regQubitSet R) L) {g : LowGate} {e : ℕ}
    (hg : sf_WF m (L ∪ regQubitSet R) g e) : sf_WF m L (inWindow R g) (e + R.width) := by
  rw [inWindow, ite_eq_right (Nat.pos_iff_ne_zero.mp hR)]
  have hB := sf_allocBits_window R
  have hcard : (L ∪ regQubitSet R).card = L.card + R.width := by
    rw [Finset.card_union_of_disjoint hd.symm, card_regQubitSet]; rfl
  obtain ⟨ag, pg, wg⟩ := hg true
  have hdealloc : move (!true) (regQubitSet R) (L ∪ regQubitSet R) = L := by
    simp [move]; exact Finset.union_sdiff_cancel_right hd.symm
  have hext : move true (regQubitSet R) L = L ∪ regQubitSet R := by simp [move]
  apply Hybrid.WalkFact.of_forward
  · simp only [after, hB, hext, ag, hdealloc]
  · simp only [peak, after, hB, hext, ag, hdealloc, pg, hcard]
    have : (L.card + R.width) = (L ∪ regQubitSet R).card := hcard.symm
    omega
  · simp only [WellFormed, after, hB, hext, ag]
    refine ⟨?_, wg, ?_⟩
    · simp [MoveOK]; exact hd
    · simp [MoveOK]

/-! ## sequence facts -/

theorem sf_sequence_fact_le (m : NegationMethod) (L : Finset ℕ) (E : ℕ) : ∀ l : List LowGate,
    (∀ g ∈ l, ∃ e ≤ E, sf_WF m L g e) → ∃ e ≤ E, sf_WF m L (LowGate.sequence l) e
  | [], _ => ⟨0, Nat.zero_le _, Hybrid.WalkFact.id⟩
  | g :: gs, h => by
    obtain ⟨e1, he1, w1⟩ := h g (by simp)
    obtain ⟨e2, he2, w2⟩ := sf_sequence_fact_le m L E gs (fun x hx => h x (by simp [hx]))
    exact ⟨max e1 e2, max_le he1 he2, w1.seq w2⟩

theorem sf_sequence_fact_max (m : NegationMethod) (L : Finset ℕ) (l : List LowGate) (E : ℕ)
    (h : ∀ g ∈ l, ∃ e ≤ E, sf_WF m L g e) (hE : ∃ g ∈ l, sf_WF m L g E) :
    sf_WF m L (LowGate.sequence l) E := by
  induction l with
  | nil => obtain ⟨g, hg, _⟩ := hE; simp at hg
  | cons g gs ih =>
    obtain ⟨e1, he1, w1⟩ := h g (by simp)
    obtain ⟨g', hg', w'⟩ := hE
    rcases List.mem_cons.mp hg' with rfl | hg'
    · obtain ⟨e2, he2, w2⟩ := sf_sequence_fact_le m L E gs (fun x hx => h x (by simp [hx]))
      exact (w'.seq w2).congr (max_eq_left he2)
    · have := ih (fun x hx => h x (by simp [hx])) ⟨g', hg', w'⟩
      exact (w1.seq this).congr (max_eq_right he1)


/-! ## N4 -/

theorem sf_used_le_inWindow (R : Reg) (G : LowGate) : G.usedQubits ⊆ (inWindow R G).usedQubits := by
  unfold inWindow
  split_ifs
  · exact Finset.Subset.refl _
  · simp only [LowGate.usedQubits]
    exact fun x hx => by simp [hx]

theorem sf_lowPrim_walk (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ)
    (hw : 0 < lay.car.width) (hd : _root_.Disjoint (regQubitSet lay.car) L) (o : KOp)
    (ho : sf_Supp (.gadget p lay) L lay.car o) :
    (sf_isKick o → sf_WF m L (lowPrim (.gadget p lay) o) lay.car.width) ∧
    (¬ sf_isKick o → sf_WF m L (lowPrim (.gadget p lay) o) 0) := by
  cases o with
  | cnot c t =>
    have ho' : (LowGate.CNOT c t).usedQubits ⊆ L := ho
    exact ⟨fun h => h.elim, fun _ => sf_primOnly_walk m (LowGate.CNOT c t) rfl L ho'⟩
  | tof a b t =>
    have ho' : (LowGate.Toffoli a b t).usedQubits ⊆ L := ho
    exact ⟨fun h => h.elim, fun _ => sf_primOnly_walk m (LowGate.Toffoli a b t) rfl L ho'⟩
  | kick q θ =>
    have ho' : (inWindow lay.car (sf_kickBody p lay q θ)).usedQubits ⊆ L ∪ regQubitSet lay.car := ho
    have e : lowPrim (.gadget p lay) (.kick q θ) = inWindow lay.car (sf_kickBody p lay q θ) := rfl
    rw [e]
    have hb := sf_primOnly_walk m (sf_kickBody p lay q θ) (sf_lower_primOnly _ _) (L ∪ regQubitSet lay.car)
      ((sf_used_le_inWindow _ _).trans ho')
    have := sf_N3_window m lay.car hw hd hb
    exact ⟨fun _ => by simpa using this, fun h => absurd trivial h⟩
  | kreg Q s c =>
    have ho' : (inWindow lay.car (sf_kregBody p lay Q s c)).usedQubits ⊆ L ∪ regQubitSet lay.car := ho
    have e : lowPrim (.gadget p lay) (.kreg Q s c) = inWindow lay.car (sf_kregBody p lay Q s c) := rfl
    rw [e]
    have hb := sf_primOnly_walk m (sf_kregBody p lay Q s c) (sf_lower_primOnly _ _) (L ∪ regQubitSet lay.car)
      ((sf_used_le_inWindow _ _).trans ho')
    have := sf_N3_window m lay.car hw hd hb
    exact ⟨fun _ => by simpa using this, fun h => absurd trivial h⟩
  | child a X Z => exact ⟨fun h => h.elim, fun _ => Hybrid.WalkFact.id⟩
  | cchild a b X Z => exact ⟨fun h => h.elim, fun _ => Hybrid.WalkFact.id⟩

theorem sf_N4_opsLow_gadget_walk (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ)
    (ops : List KOp) (hcar : 0 < lay.car.width) (hd : _root_.Disjoint (regQubitSet lay.car) L)
    (hsup : ∀ o ∈ ops, sf_Supp (.gadget p lay) L lay.car o) :
    ∃ e, e ≤ lay.car.width ∧ sf_WF m L (opsLow (.gadget p lay) ops) e ∧
      ((∃ o ∈ ops, sf_isKick o) → e = lay.car.width) := by
  by_cases hk : ∃ o ∈ ops, sf_isKick o
  · refine ⟨lay.car.width, le_rfl, ?_, fun _ => rfl⟩
    unfold opsLow
    apply sf_sequence_fact_max
    · intro g hg
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
      have := sf_lowPrim_walk m p lay L hcar hd o (hsup o ho)
      by_cases h : sf_isKick o
      · exact ⟨_, le_rfl, this.1 h⟩
      · exact ⟨0, Nat.zero_le _, this.2 h⟩
    · obtain ⟨o, ho, h⟩ := hk
      exact ⟨_, List.mem_map_of_mem ho, (sf_lowPrim_walk m p lay L hcar hd o (hsup o ho)).1 h⟩
  · refine ⟨0, Nat.zero_le _, ?_, fun h => absurd h hk⟩
    unfold opsLow
    apply Hybrid.sequence_fact
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
    exact (sf_lowPrim_walk m p lay L hcar hd o (hsup o ho)).2 (fun h => hk ⟨o, ho, h⟩)

theorem sf_lowPrim_primOnly0 (p : KParams) (lay : KLayout) (hcar : lay.car.width = 0) (o : KOp) :
    (lowPrim (.gadget p lay) o).primOnly = true := by
  cases o with
  | cnot c t => rfl
  | tof a b t => rfl
  | kick q θ =>
    have e : lowPrim (.gadget p lay) (.kick q θ) = inWindow lay.car (sf_kickBody p lay q θ) := rfl
    rw [e, sf_N3_zero _ hcar]; exact sf_lower_primOnly _ _
  | kreg Q s c =>
    have e : lowPrim (.gadget p lay) (.kreg Q s c) = inWindow lay.car (sf_kregBody p lay Q s c) := rfl
    rw [e, sf_N3_zero _ hcar]; exact sf_lower_primOnly _ _
  | child a X Z => rfl
  | cchild a b X Z => rfl

theorem sf_N4_opsLow_gadget_walk0 (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ)
    (ops : List KOp) (hcar : lay.car.width = 0) (hsup : ∀ o ∈ ops, (lowPrim (.gadget p lay) o).usedQubits ⊆ L) :
    sf_WF m L (opsLow (.gadget p lay) ops) 0 := by
  unfold opsLow
  apply sf_primOnly_walk
  · apply sf_sequence_primOnly
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
    exact sf_lowPrim_primOnly0 p lay hcar o
  · apply sf_used_sequence_subset
    intro g hg
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
    exact hsup o ho

/-! ## N2 gadget names -/

/-! ## N2 (gadget names) by hand, lane K -/

theorem lk_KG_low_used (W : ℕ) (g : Kick.KG) (S : Finset ℕ) (h : ∀ q ∈ sf_kgNames g, q ∈ S) :
    (g.low W).usedQubits ⊆ S := by
  intro x hx
  apply h
  cases g <;> simp only [Kick.KG.low, LowGate.CPhase] at hx
  all_goals (try split_ifs at hx)
  all_goals (simp only [LowGate.usedQubits, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx)
  all_goals (simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false]; aesop)

theorem lk_lower_used (W : ℕ) (ops : List Kick.KG) (S : Finset ℕ)
    (h : ∀ g ∈ ops, ∀ q ∈ sf_kgNames g, q ∈ S) : (Kick.lower W ops).usedQubits ⊆ S := by
  unfold Kick.lower
  apply sf_used_sequence_subset
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact lk_KG_low_used W a S (h a ha)

theorem lk_siteKickOps_names (q K W : ℕ) (g c : ℕ → ℕ) (S : Finset ℕ) (hq : q ∈ S)
    (hg : ∀ i, i < W - 3 → g i ∈ S) (hc : ∀ i, 1 ≤ i → i ≤ W - 3 → c i ∈ S) :
    ∀ k ∈ Kick.siteKickOps q K W g c, ∀ x ∈ sf_kgNames k, x ∈ S := by
  intro k hk x hx
  simp only [Kick.siteKickOps, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_reverse] at hk
  rcases hk with ((⟨st, ⟨i, hi, rfl⟩, hk⟩ | hk) | ⟨st, ⟨i, hi, rfl⟩, hk⟩) | hk
  · split_ifs at hk with h0 h1 h2 <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
      (try rcases hk with rfl | rfl | rfl | rfl | rfl) <;>
      simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      (try rcases hx with rfl | rfl | rfl) <;>
      first | exact hq | exact hg _ (by omega) | exact hc _ (by omega) (by omega)
  · split_ifs at hk with h0 <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hc _ h0 le_rfl
  · split_ifs at hk with h0 h1 h2 <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;>
      (try rcases hk with rfl | rfl | rfl | rfl | rfl) <;>
      simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      (try rcases hx with rfl | rfl | rfl) <;>
      first | exact hq | exact hg _ (by omega) | exact hc _ (by omega) (by omega)
  · split_ifs at hk with h0 <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    subst hk
    simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hq

theorem lk_rowOps_names (a : ℕ → Option ℕ) (L : ℕ) (d : ℤ) (x c : ℕ → ℕ) (S : Finset ℕ)
    (ha : ∀ i q, a i = some q → q ∈ S) (hx0 : x 0 ∈ S) (hx : ∀ i, i < L → x i ∈ S)
    (hc : ∀ i, 1 ≤ i → i + 2 ≤ L → c i ∈ S) :
    ∀ k ∈ Kick.rowOps a L d x c, ∀ y ∈ sf_kgNames k, y ∈ S := by
  intro k hk y hy
  have hflip : k ∈ (if d < 0 then (List.range (L - 1)).map fun i => Kick.KG.x (x i) else []) → y ∈ S := by
    intro hm
    split_ifs at hm
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      simp only [List.mem_range] at hi
      simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; exact hx _ (by omega)
    · simp at hm
  unfold Kick.rowOps at hk
  dsimp only at hk
  by_cases hL1 : L = 1
  · rw [ite_eq_left hL1] at hk
    simp only [List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact hflip hk
    · cases h0 : a 0 with
      | none => simp [h0] at hk
      | some q =>
        simp only [h0, List.mem_cons, List.not_mem_nil, or_false] at hk
        subst hk
        simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy; exact ha 0 _ h0
    · exact hflip hk
  · rw [ite_eq_right hL1] at hk
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_reverse] at hk
    rcases hk with (hk | ((⟨st, ⟨i, hi, rfl⟩, hk⟩ | hk | hk) | ⟨st, ⟨i, hi, rfl⟩, hk⟩)) | hk
    · exact hflip hk
    · cases hai : a i with
      | none =>
        simp only [hai] at hk
        split_ifs at hk with h0
        · simp at hk
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          subst hk
          simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact hx _ (by omega)
          · exact hc _ (by omega) (by omega)
          · exact hc _ (by omega) (by omega)
      | some ai =>
        simp only [hai] at hk
        split_ifs at hk with h0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          subst hk
          simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact ha _ _ hai
          · exact hx _ (by omega)
          · exact hc _ (by omega) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl <;>
            simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
            rcases hy with rfl | rfl | rfl <;>
            first | exact ha _ _ hai | exact hx _ (by omega) | exact hc _ (by omega) (by omega)
    · split_ifs at hk with hq0
      · cases haq : a (L - 2) with
        | none => simp [haq] at hk
        | some aq =>
          simp only [haq, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
            rcases hy with rfl | rfl | rfl <;>
            first | exact ha _ _ haq | exact hx0
      · cases haq : a (L - 2) with
        | none =>
          simp only [haq, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
            rcases hy with rfl | rfl | rfl <;>
            first | exact hx _ (by omega) | exact hc _ (by omega) (by omega)
        | some aq =>
          simp only [haq, List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
            rcases hy with rfl | rfl | rfl <;>
            first | exact ha _ _ haq | exact hx _ (by omega) | exact hc _ (by omega) (by omega)
    · cases haq : a (L - 1) with
      | none => simp [haq] at hk
      | some t =>
        simp only [haq, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
        simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl
        exact ha _ _ haq
    · cases hai : a i with
      | none =>
        simp only [hai] at hk
        split_ifs at hk with h0
        · simp at hk
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl <;>
            simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
            rcases hy with rfl | rfl | rfl <;>
            first | exact hx _ (by omega) | exact hc _ (by omega) (by omega)
      | some ai =>
        simp only [hai] at hk
        split_ifs at hk with h0 <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        all_goals rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          simp only [sf_kgNames, List.mem_cons, List.not_mem_nil, or_false] at hy <;>
          rcases hy with rfl | rfl | rfl <;>
          first | exact ha _ _ hai | exact hx _ (by omega) | exact hc _ (by omega) (by omega)
    · exact hflip hk

theorem lk_regKickOps_names (V : List ℕ) (sg : Bool) (rows : List (ℕ × ℤ)) (W G : ℕ) (g c : ℕ → ℕ)
    (S : Finset ℕ) (B : ℕ) (hrows : ∀ r ∈ rows, ((r.1 : ℤ) - G).toNat ≤ B)
    (hV : ∀ i, i < V.length → V.getD i 0 ∈ S) (hV' : V.getD (V.length - 1) 0 ∈ S)
    (hg : ∀ j, j ≤ B ∨ j < W → g j ∈ S) (hc : ∀ i, 1 ≤ i → i + 2 ≤ W → c i ∈ S) :
    ∀ k ∈ Kick.regKickOps V sg rows W G g c, ∀ y ∈ sf_kgNames k, y ∈ S := by
  intro k hk y hy
  simp only [Kick.regKickOps, List.mem_flatMap] at hk
  obtain ⟨r, hr, hk⟩ := hk
  have hlo := hrows r hr
  refine lk_rowOps_names _ _ _ _ _ S ?_ ?_ ?_ ?_ k hk y hy
  · intro i q h
    split_ifs at h with h1 h2
    · simp only [Option.some.injEq] at h; subst h; exact hV _ (by omega)
    · simp only [Option.some.injEq] at h; subst h; exact hV'
  · exact hg _ (Or.inl (by omega))
  · intro i hi; exact hg _ (Or.inr (by omega))
  · intro i h1 h2; exact hc _ h1 (by omega)

theorem lk_qAt_mem (A : List ℕ) (i : ℕ) : qAt A i ∈ A.toFinset ∪ {0} := by
  unfold qAt
  by_cases h : i < A.length
  · rw [List.getD_eq_getElem _ _ h]; simp [List.getElem_mem]
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem lk_qAt_mem_lt (A : List ℕ) (i : ℕ) (h : i < A.length) : qAt A i ∈ A.toFinset := by
  unfold qAt; rw [List.getD_eq_getElem _ _ h]; simp [List.getElem_mem]

theorem lk_inWindow_used (R : Reg) (g : LowGate) :
    (inWindow R g).usedQubits ⊆ regQubitSet R ∪ g.usedQubits := by
  unfold inWindow
  split_ifs
  · exact Finset.subset_union_right
  · simp only [LowGate.usedQubits]
    intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with hx | hx | hx
    · apply Finset.mem_union_left
      simp only [extRegGrowQubits, ExtReg.grow, windowReg, ExtReg.withReserve, ExtReg.newBits, Reg.take, Reg.append,
        Reg.empty, List.mem_toFinset, List.nil_append, regQubitSet] at hx ⊢
      exact List.mem_of_mem_take hx
    · exact Finset.mem_union_right _ hx
    · simp at hx

/-- N2a (coarse, site kick): the gadget names only its arguments, or qubit `0` (out-of-range `qAt`). -/
theorem sf_N2a_site (W q K : ℕ) (g c : List ℕ) :
    (Kick.lower W (Kick.siteKickOps q K W (qAt g) (fun i => qAt c (i - 1)))).usedQubits ⊆
      {q} ∪ g.toFinset ∪ c.toFinset ∪ {0} := by
  apply lk_lower_used
  apply lk_siteKickOps_names
  · simp
  · intro i _; have := lk_qAt_mem g i; simp only [Finset.mem_union] at this ⊢; tauto
  · intro i _ _; have := lk_qAt_mem c (i - 1); simp only [Finset.mem_union] at this ⊢; tauto

/-- N2a (coarse, register kick). -/
theorem sf_N2a_reg (V : List ℕ) (sg : Bool) (rows : List (ℕ × ℤ)) (W G : ℕ) (g c : List ℕ) :
    (Kick.lower W (Kick.regKickOps V sg rows W G (qAt g) (fun i => qAt c (i - 1)))).usedQubits ⊆
      V.toFinset ∪ g.toFinset ∪ c.toFinset ∪ {0} := by
  apply lk_lower_used
  apply lk_regKickOps_names V sg rows W G _ _ _ ((rows.map fun r => ((r.1 : ℤ) - G).toNat).sum)
  · intro r hr
    have : ((r.1 : ℤ) - G).toNat ∈ rows.map fun r => ((r.1 : ℤ) - G).toNat := List.mem_map.mpr ⟨r, hr, rfl⟩
    exact List.le_sum_of_mem this
  · intro i hi
    have : V.getD i 0 ∈ V := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr this)))
  · by_cases h : V.length = 0
    · rw [List.getD_eq_default _ _ (by omega)]; simp
    · have : V.getD (V.length - 1) 0 ∈ V := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr this)))
  · intro j _; have := lk_qAt_mem g j; simp only [Finset.mem_union] at this ⊢; tauto
  · intro i _ _; have := lk_qAt_mem c (i - 1); simp only [Finset.mem_union] at this ⊢; tauto

/-- N2b (in range, site kick). -/
theorem sf_N2b_site (p : KParams) (lay : KLayout) (q : ℕ) (θ : ℚ) (_hW : 4 ≤ p.W)
    (hcat : p.W - 3 ≤ lay.cat.width) (hcar : p.W - 3 ≤ lay.car.width) :
    (lowKick (.gadget p lay) q θ).usedQubits ⊆ {q} ∪ regQubitSet lay.cat ∪ regQubitSet lay.car := by
  rw [sf_lowKick_gadget]
  refine (lk_inWindow_used _ _).trans (Finset.union_subset ?_ ?_)
  · exact fun x hx => Finset.mem_union_right _ hx
  · unfold sf_kickBody
    apply lk_lower_used
    apply lk_siteKickOps_names
    · simp
    · intro i hi
      have := lk_qAt_mem_lt lay.cat.qubits i (by simp only [Reg.width] at hcat; omega)
      simp only [regQubitSet, Finset.mem_union]; tauto
    · intro i h1 h2
      have := lk_qAt_mem_lt lay.car.qubits (i - 1) (by simp only [Reg.width] at hcar; omega)
      simp only [regQubitSet, Finset.mem_union]; tauto

/-- N2b (in range, register kick); `car.width ≥ W - 2` is tight (index `W - 3`). -/
theorem sf_N2b_reg (p : KParams) (lay : KLayout) (Q : List ℕ) (s : Bool) (coef : ℚ) (hW : 4 ≤ p.W)
    (hcat : p.W ≤ lay.cat.width) (hcar : p.W - 2 ≤ lay.car.width) (hQ : 0 < Q.length) :
    (lowKreg (.gadget p lay) Q s coef).usedQubits ⊆ Q.toFinset ∪ regQubitSet lay.cat ∪ regQubitSet lay.car := by
  rw [sf_lowKreg_gadget]
  refine (lk_inWindow_used _ _).trans (Finset.union_subset ?_ ?_)
  · exact fun x hx => Finset.mem_union_right _ hx
  · unfold sf_kregBody
    apply lk_lower_used
    apply lk_regKickOps_names _ _ _ _ _ _ _ _ (p.W - 1)
    · intro r hr
      simp only [Kick.rowsOfK, List.mem_filter, decide_eq_true_eq] at hr
      omega
    · intro i hi
      have : Q.getD i 0 ∈ Q := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr this))
    · have : Q.getD (Q.length - 1) 0 ∈ Q := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr this))
    · intro j hj
      have := lk_qAt_mem_lt lay.cat.qubits j (by simp only [Reg.width] at hcat; omega)
      simp only [regQubitSet, Finset.mem_union]; tauto
    · intro i h1 h2
      have := lk_qAt_mem_lt lay.car.qubits (i - 1) (by simp only [Reg.width] at hcar; omega)
      simp only [regQubitSet, Finset.mem_union]; tauto

/-- N4' (`opsLow_gadget_fwd`, proofs/N8.md): forward walk of the gadget fold; peak `≤ |L| + car.width`, equal if the
stream has a kick/kreg. -/
theorem sf_opsLow_gadget_fwd (m : NegationMethod) (p : KParams) (lay : KLayout) (L : Finset ℕ)
    (ops : List KOp) (hw : 0 < lay.car.width) (hd : _root_.Disjoint (regQubitSet lay.car) L)
    (hs : sf_OpsSupp p lay L ops) :
    after (opsLow (.gadget p lay) ops) true L = L ∧
    peak (scratchFor m) (opsLow (.gadget p lay) ops) true L ≤ L.card + lay.car.width ∧
    ((∃ o ∈ ops, sf_isKick o) →
      peak (scratchFor m) (opsLow (.gadget p lay) ops) true L = L.card + lay.car.width) := by
  have key : ∀ o ∈ ops, after (lowPrim (.gadget p lay) o) true L = L := fun o ho =>
    (sf_lowPrim_fwd m p lay L hw hd o (hs o ho)).1
  have hseq := sf_seq_fwd (scratchFor m) L lay.car.width (ops.map (lowPrim (.gadget p lay)))
    (by
      intro g hg
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg
      have := sf_lowPrim_fwd m p lay L hw hd o (hs o ho)
      exact ⟨this.1, this.2.1⟩)
  refine ⟨hseq.1, hseq.2, ?_⟩
  rintro ⟨o, ho, hk⟩
  have h1 := (sf_lowPrim_fwd m p lay L hw hd o (hs o ho)).2.2 hk
  have h2 := sf_le_peak_seq (scratchFor m) L (ops.map (lowPrim (.gadget p lay)))
    (by intro g hg; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hg; exact key o ho)
    (lowPrim (.gadget p lay) o) (List.mem_map_of_mem ho)
  exact le_antisymm hseq.2 (h1 ▸ h2)


/-- A partner list: duplicate-free, inside `U` or inside `V`. -/
def SideOn (U V Q : List ℕ) : Prop := Q.Nodup ∧ ((∀ q ∈ Q, q ∈ U) ∨ (∀ q ∈ Q, q ∈ V))


theorem SideOn.sub {U V Q : List ℕ} (h : SideOn U V Q) : ∀ q ∈ Q, q ∈ U ++ V := by
  intro q hq
  rcases h.2 with h | h
  · exact List.mem_append_left _ (h q hq)
  · exact List.mem_append_right _ (h q hq)


def OneSide (U V : List ℕ) (R : Reg) : Prop := (∀ q ∈ R.qubits, q ∈ U) ∨ (∀ q ∈ R.qubits, q ∈ V)


theorem OneSide.sub {U V : List ℕ} {R : Reg} (h : OneSide U V R) : ∀ q ∈ R.qubits, q ∈ U ++ V := by
  intro q hq
  rcases h with h | h
  · exact List.mem_append_left _ (h q hq)
  · exact List.mem_append_right _ (h q hq)


def sf_OKo (S : ℕ → Prop) (U V : List ℕ) (m : ℕ) (o : KOp) : Prop :=
  o.isChild = false → (∀ q ∈ o.qubits, S q) ∧
    ∀ Q s c, o = KOp.kreg Q s c → SideOn U V Q ∧ m ≤ Q.length


theorem sf_OKo_cnot (S : ℕ → Prop) (U V : List ℕ) (m : ℕ) (c t : ℕ) (hc : S c) (ht : S t) :
    sf_OKo S U V m (.cnot c t) := by
  intro _
  refine ⟨?_, by intro Q s c' h; cases h⟩
  intro q hq; simp [KOp.qubits] at hq; rcases hq with rfl | rfl <;> assumption


theorem sf_OKo_tof (S : ℕ → Prop) (U V : List ℕ) (m : ℕ) (a b t : ℕ) (ha : S a) (hb : S b) (ht : S t) :
    sf_OKo S U V m (.tof a b t) := by
  intro _
  refine ⟨?_, by intro Q s c' h; cases h⟩
  intro q hq; simp [KOp.qubits] at hq; rcases hq with rfl | rfl | rfl <;> assumption


theorem sf_OKo_kick (S : ℕ → Prop) (U V : List ℕ) (m : ℕ) (a : ℕ) (θ : ℚ) (ha : S a) :
    sf_OKo S U V m (.kick a θ) := by
  intro _
  refine ⟨?_, by intro Q s c' h; cases h⟩
  intro q hq; simp [KOp.qubits] at hq; subst hq; assumption


theorem sf_OKo_kreg (S : ℕ → Prop) (U V : List ℕ) (m : ℕ) (hKS : ∀ q, q ∈ U ++ V → S q) (Q : List ℕ)
    (s : Bool) (c : ℚ) (hQ : SideOn U V Q) (hm : m ≤ Q.length) : sf_OKo S U V m (.kreg Q s c) := by
  intro _
  refine ⟨fun q hq => hKS q (hQ.sub q hq), ?_⟩
  intro Q' s' c' h; cases h; exact ⟨hQ, hm⟩


theorem sf_kreg'_ok (S : ℕ → Prop) (U V : List ℕ) (hKS : ∀ q, q ∈ U ++ V → S q) (cfg : Cfg) (Q : List ℕ)
    (s : Bool) (coef : ℚ) (hQ : SideOn U V Q) : ∀ o ∈ kreg' cfg Q s coef, sf_OKo S U V cfg.mstar o := by
  intro o ho
  unfold kreg' at ho
  split_ifs at ho with hm
  · simp only [List.mem_singleton] at ho; subst ho; exact sf_OKo_kreg S U V _ hKS Q s coef hQ hm
  · simp only [List.mem_map] at ho
    obtain ⟨qw, hqw, rfl⟩ := ho
    exact sf_OKo_kick S U V _ _ _ (hKS _ (hQ.sub _ (List.of_mem_zip hqw).1))


theorem sf_addAcc_good (U V : List ℕ) (d : List Part) (Q : List ℕ) (s : Bool) (coef : ℚ)
    (hd : ∀ R ∈ d, SideOn U V R.1) (hQ : SideOn U V Q) :
    ∀ R ∈ addAcc d Q s coef, SideOn U V R.1 := by
  intro R hR
  unfold addAcc at hR
  split_ifs at hR
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hR
    have := hd e he
    split_ifs
    · exact this
    · exact this
  · rcases List.mem_append.1 hR with h | h
    · exact hd R h
    · simp only [List.mem_singleton] at h; subst h; exact hQ


theorem sf_ublock_ok (S : ℕ → Prop) (U V : List ℕ) (hKS : ∀ q, q ∈ U ++ V → S q) (cfg : Cfg) (b : ℕ) (hb : S b)
    (regs acc : List Part) (hr : ∀ R ∈ regs, SideOn U V R.1) (ha : ∀ R ∈ acc, SideOn U V R.1) :
    (∀ o ∈ (ublock cfg b regs acc).1, sf_OKo S U V cfg.mstar o) ∧ ∀ R ∈ (ublock cfg b regs acc).2, SideOn U V R.1 := by
  unfold ublock
  have key : ∀ (regs : List Part) (st : List KOp × ℚ × List Part), (∀ R ∈ regs, SideOn U V R.1) →
      (∀ o ∈ st.1, sf_OKo S U V cfg.mstar o) → (∀ R ∈ st.2.2, SideOn U V R.1) →
      let r := (regs.foldl (fun (st : List KOp × ℚ × List Part) R =>
        let (Q, s, coef) := R
        let fan := Q.map fun q => KOp.cnot b q
        (st.1 ++ fan ++ kreg' cfg Q s (-coef / 2) ++ fan, st.2.1 + coef / 2 * sumw Q.length s,
          addAcc st.2.2 Q s (coef / 2))) st)
      (∀ o ∈ r.1, sf_OKo S U V cfg.mstar o) ∧ ∀ R ∈ r.2.2, SideOn U V R.1 := by
    intro regs
    induction regs with
    | nil => intro st _ h1 h2; exact ⟨h1, h2⟩
    | cons R regs ih =>
      intro st hR h1 h2
      apply ih _ (fun R' hR' => hR R' (List.mem_cons_of_mem _ hR'))
      · obtain ⟨Q, s, coef⟩ := R
        have hg := hR _ List.mem_cons_self
        intro o ho
        simp only [List.mem_append, List.mem_map] at ho
        rcases ho with ((ho | ⟨q, hq, rfl⟩) | ho) | ⟨q, hq, rfl⟩
        · exact h1 o ho
        · exact sf_OKo_cnot S U V _ _ _ hb (hKS _ (hg.sub q hq))
        · exact sf_kreg'_ok S U V hKS cfg _ _ _ hg o ho
        · exact sf_OKo_cnot S U V _ _ _ hb (hKS _ (hg.sub q hq))
      · obtain ⟨Q, s, coef⟩ := R
        have hg := hR _ List.mem_cons_self
        exact sf_addAcc_good U V _ _ _ _ h2 hg
  obtain ⟨k1, k2⟩ := key regs ([], 0, acc) hr (by simp) ha
  refine ⟨?_, k2⟩
  intro o ho
  simp only [List.mem_append, List.mem_singleton] at ho
  rcases ho with ho | rfl
  · exact k1 o ho
  · exact sf_OKo_kick S U V _ _ _ hb


theorem sf_block_ok (S : ℕ → Prop) (U V : List ℕ) (hKS : ∀ q, q ∈ U ++ V → S q) (cfg : Cfg) (ctrl : Option ℕ)
    (hct : ∀ c, ctrl = some c → S c ∧ S cfg.t) (b : ℕ) (hb : S b) (regs : List Part) (A : Acc)
    (hr : ∀ R ∈ regs, SideOn U V R.1) (hA : ∀ R ∈ A.acc, SideOn U V R.1) (hC : ∀ R ∈ A.cacc, SideOn U V R.1) :
    (∀ o ∈ (block cfg ctrl b regs A).1, sf_OKo S U V cfg.mstar o) ∧ (∀ R ∈ (block cfg ctrl b regs A).2.acc, SideOn U V R.1) ∧
      ∀ R ∈ (block cfg ctrl b regs A).2.cacc, SideOn U V R.1 := by
  have hr' : ∀ R ∈ regs.filter (·.1 ≠ []), SideOn U V R.1 := fun R hR => hr R (List.mem_of_mem_filter hR)
  unfold block
  dsimp only
  generalize regs.filter (·.1 ≠ []) = rs at hr'
  split
  · exact ⟨by simp, hA, hC⟩
  · cases ctrl with
    | none =>
      obtain ⟨h1, h2⟩ := sf_ublock_ok S U V hKS cfg b hb rs A.acc hr' hA
      exact ⟨h1, h2, hC⟩
    | some c =>
      obtain ⟨hc, ht⟩ := hct c rfl
      dsimp only
      split
      · obtain ⟨h1, h2⟩ := sf_ublock_ok S U V hKS cfg cfg.t ht rs A.acc hr' hA
        refine ⟨?_, h2, hC⟩
        intro o ho
        simp only [List.mem_append, List.mem_singleton] at ho
        rcases ho with (rfl | ho) | rfl
        · exact sf_OKo_tof S U V _ _ _ _ hc hb ht
        · exact h1 o ho
        · exact sf_OKo_tof S U V _ _ _ _ hc hb ht
      · have hm1 : ∀ R ∈ rs.map (fun R : Part => (R.1, R.2.1, R.2.2 / 2)), SideOn U V R.1 := by
          intro R hR; obtain ⟨R', h', rfl⟩ := List.mem_map.1 hR; exact hr' R' h'
        have hm2 : ∀ R ∈ rs.map (fun R : Part => (R.1, R.2.1, -R.2.2 / 2)), SideOn U V R.1 := by
          intro R hR; obtain ⟨R', h', rfl⟩ := List.mem_map.1 hR; exact hr' R' h'
        obtain ⟨h1, h2⟩ := sf_ublock_ok S U V hKS cfg b hb _ A.acc hm1 hA
        obtain ⟨h3, h4⟩ := sf_ublock_ok S U V hKS cfg b hb _ _ hm2 h2
        refine ⟨?_, h4, ?_⟩
        · intro o ho
          simp only [List.mem_append, List.mem_singleton] at ho
          rcases ho with ((ho | rfl) | ho) | rfl
          · exact h1 o ho
          · exact sf_OKo_cnot S U V _ _ _ hc hb
          · exact h3 o ho
          · exact sf_OKo_cnot S U V _ _ _ hc hb
        · show ∀ R ∈ rs.foldl (fun d R => addAcc d R.1 R.2.1 (R.2.2 / 2)) A.cacc, SideOn U V R.1
          have key : ∀ (l : List Part), (∀ R ∈ l, SideOn U V R.1) → ∀ d : List Part, (∀ R ∈ d, SideOn U V R.1) →
              ∀ R ∈ l.foldl (fun d R => addAcc d R.1 R.2.1 (R.2.2 / 2)) d, SideOn U V R.1 := by
            intro l
            induction l with
            | nil => intro _ d hd; exact hd
            | cons R l ih =>
              intro hl d hd
              exact ih (fun R' hR' => hl R' (List.mem_cons_of_mem _ hR'))
                _ (sf_addAcc_good U V d _ _ _ hd (hl R List.mem_cons_self))
          exact key rs hr' _ hC


theorem sf_flush_ok (S : ℕ → Prop) (U V : List ℕ) (hKS : ∀ q, q ∈ U ++ V → S q) (cfg : Cfg) (ctrl : Option ℕ)
    (hct : ∀ c, ctrl = some c → S c ∧ S cfg.t) (A : Acc)
    (hA : ∀ R ∈ A.acc, SideOn U V R.1) (hC : ∀ R ∈ A.cacc, SideOn U V R.1) :
    ∀ o ∈ flush cfg ctrl A, sf_OKo S U V cfg.mstar o := by
  have key : ∀ (pre : List KOp) (acc : List Part), (∀ o ∈ pre, sf_OKo S U V cfg.mstar o) → (∀ R ∈ acc, SideOn U V R.1) →
      ∀ o ∈ pre ++ acc.flatMap (fun R => kreg' cfg R.1 R.2.1 R.2.2), sf_OKo S U V cfg.mstar o := by
    intro pre acc hp ha o ho
    rcases List.mem_append.1 ho with h | h
    · exact hp o h
    · obtain ⟨R, hR, h⟩ := List.mem_flatMap.1 h
      exact sf_kreg'_ok S U V hKS cfg _ _ _ (ha R hR) o h
  unfold flush
  cases ctrl with
  | none => exact key [] A.acc (by simp) hA
  | some c =>
    cases hcc : A.cacc with
    | nil => exact key [] A.acc (by simp) hA
    | cons e es =>
      obtain ⟨hc, ht⟩ := hct c rfl
      rw [hcc] at hC
      obtain ⟨h1, h2⟩ := sf_ublock_ok S U V hKS cfg c hc _ A.acc hC hA
      exact key _ _ h1 h2


/-- Event-level support predicate. -/
def sf_EvOK (S : ℕ → Prop) (U V : List ℕ) (ctrl : Option ℕ) : Ev → Prop
  | .op (.cnot c t) => S c ∧ S t
  | .op (.tof a b t) => S a ∧ S b ∧ S t
  | .op (.tap _ a b) => S a ∧ S b
  | .op (.ctap _ c a b) => ctrl = some c ∧ S a ∧ S b
  | .op (.child ..) => True
  | .op (.cchild ..) => True
  | .blk b regs => S b ∧ ∀ R ∈ regs, SideOn U V R.1
  | .fl => True


def sf_Inv (S : ℕ → Prop) (U V : List ℕ) (m : ℕ) (st : List KOp × Acc) : Prop :=
  (∀ o ∈ st.1, sf_OKo S U V m o) ∧ (∀ R ∈ st.2.acc, SideOn U V R.1) ∧ ∀ R ∈ st.2.cacc, SideOn U V R.1


theorem sf_realiseStep_inv (S : ℕ → Prop) (U V : List ℕ) (hKS : ∀ q, q ∈ U ++ V → S q) (cfg : Cfg) (ctrl : Option ℕ)
    (hct : ∀ c, ctrl = some c → S c ∧ S cfg.t) (st : List KOp × Acc) (e : Ev) (hst : sf_Inv S U V cfg.mstar st)
    (he : sf_EvOK S U V ctrl e) : sf_Inv S U V cfg.mstar (AF11.SFB.sf_realiseStep cfg ctrl st e) := by
  obtain ⟨h1, h2, h3⟩ := hst
  cases e with
  | op o =>
    simp only [AF11.SFB.sf_realiseStep]
    refine ⟨?_, h2, h3⟩
    intro o' ho'
    rcases List.mem_append.1 ho' with h | h
    · exact h1 o' h
    · cases o with
      | cnot c t =>
        simp only [List.mem_singleton] at h; subst h; exact sf_OKo_cnot S U V _ _ _ he.1 he.2
      | tof a b t =>
        simp only [List.mem_singleton] at h; subst h; exact sf_OKo_tof S U V _ _ _ _ he.1 he.2.1 he.2.2
      | tap θ a b =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · exact sf_OKo_cnot S U V _ _ _ he.1 he.2
        · exact sf_OKo_kick S U V _ _ _ he.2
        · exact sf_OKo_cnot S U V _ _ _ he.1 he.2
        · exact sf_OKo_kick S U V _ _ _ he.1
        · exact sf_OKo_kick S U V _ _ _ he.2
      | ctap θ c a b =>
        obtain ⟨hc0, ha, hb⟩ := he
        obtain ⟨hc, ht⟩ := hct c hc0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact sf_OKo_tof S U V _ _ _ _ hc ha ht
        · exact sf_OKo_cnot S U V _ _ _ ht hb
        · exact sf_OKo_kick S U V _ _ _ hb
        · exact sf_OKo_cnot S U V _ _ _ ht hb
        · exact sf_OKo_kick S U V _ _ _ ht
        · exact sf_OKo_kick S U V _ _ _ hb
        · exact sf_OKo_tof S U V _ _ _ _ hc ha ht
      | child θ X Z =>
        simp only [List.mem_singleton] at h; subst h; intro hh; simp [KOp.isChild] at hh
      | cchild c θ X Z =>
        simp only [List.mem_singleton] at h; subst h; intro hh; simp [KOp.isChild] at hh
  | blk b regs =>
    simp only [AF11.SFB.sf_realiseStep]
    obtain ⟨k1, k2, k3⟩ := sf_block_ok S U V hKS cfg ctrl hct b he.1 regs _ he.2 h2 h3
    refine ⟨?_, k2, k3⟩
    intro o ho
    rcases List.mem_append.1 ho with h | h
    · exact h1 o h
    · exact k1 o h
  | fl =>
    simp only [AF11.SFB.sf_realiseStep]
    refine ⟨?_, by simp, by simp⟩
    intro o ho
    rcases List.mem_append.1 ho with h | h
    · exact h1 o h
    · exact sf_flush_ok S U V hKS cfg ctrl hct _ h2 h3 o h


theorem sf_realise_ok (S : ℕ → Prop) (U V : List ℕ) (hKS : ∀ q, q ∈ U ++ V → S q) (cfg : Cfg) (ctrl : Option ℕ)
    (hct : ∀ c, ctrl = some c → S c ∧ S cfg.t) (evs : List Ev) (hev : ∀ e ∈ evs, sf_EvOK S U V ctrl e) :
    ∀ o ∈ realise cfg ctrl evs, sf_OKo S U V cfg.mstar o := by
  rw [AF11.SFB.sf_realise_eq]
  have key : ∀ (evs : List Ev) (st : List KOp × Acc), sf_Inv S U V cfg.mstar st → (∀ e ∈ evs, sf_EvOK S U V ctrl e) →
      sf_Inv S U V cfg.mstar (AF11.SFB.sf_realiseFrom cfg ctrl evs st) := by
    intro evs
    induction evs with
    | nil => intro st h _; exact h
    | cons e es ih =>
      intro st hst hev
      exact ih _ (sf_realiseStep_inv S U V hKS cfg ctrl hct st e hst (hev e List.mem_cons_self))
        (fun e' he' => hev e' (List.mem_cons_of_mem _ he'))
  exact (key evs ([], {}) ⟨by simp, by simp [], by simp []⟩ hev).1

/-! ### node events -/


def sf_EvK (xs zs : Reg) (ctrl : Option ℕ) : Ev → Prop
  | .op o => AFP3.OpOK xs zs ctrl o
  | .blk b regs => b ∈ xs.qubits ++ zs.qubits ∧ ∀ R ∈ regs, SideOn xs.qubits zs.qubits R.1
  | .fl => True


theorem sf_EvK_to_OK (xs zs : Reg) (ctrl : Option ℕ) (S : ℕ → Prop)
    (hKS : ∀ q, q ∈ xs.qubits ++ zs.qubits → S q) (e : Ev) (h : sf_EvK xs zs ctrl e) :
    sf_EvOK S xs.qubits zs.qubits ctrl e := by
  cases e with
  | op o =>
    cases o with
    | cnot c t => exact ⟨hKS _ h.1, hKS _ h.2⟩
    | tof a b t => exact ⟨hKS _ h.1, hKS _ h.2.1, hKS _ h.2.2⟩
    | tap θ a b => exact ⟨hKS _ h.1, hKS _ h.2⟩
    | ctap θ c a b => exact ⟨h.1, hKS _ h.2.1, hKS _ h.2.2⟩
    | child => trivial
    | cchild => trivial
  | blk b regs => exact ⟨hKS _ h.1, h.2⟩
  | fl => trivial


theorem sf_regsOf_good (S0 : Reg) (sp : Spec) (h : AFP3.SpecOK S0 sp) :
    ∀ R ∈ regsOf sp, R.1.Nodup ∧ ∀ q ∈ R.1, q ∈ S0.qubits := by
  intro R hR
  cases sp with
  | reg X s =>
    simp only [regsOf, List.mem_singleton] at hR; subst hR
    exact ⟨X.nodup, h.1⟩
  | row r L f =>
    simp only [regsOf, List.mem_filterMap, List.mem_range] at hR
    obtain ⟨j, hj, hR⟩ := hR
    split_ifs at hR with h0
    cases hR
    by_cases hjl : j < L.length
    · have hm : L.getD j Reg.empty ∈ L := by
        rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl
      exact ⟨(L.getD j Reg.empty).nodup, fun q hq => h.2.2.2 q (List.mem_flatMap.2 ⟨_, hm, hq⟩)⟩
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [Reg.empty]


theorem sf_depart_blk (U : List ℕ) (sp : SidePlan) (hsp : AFP3.SideOK U sp)
    (P : List (List ℕ × Bool × ℤ)) (K : List ℕ → Prop) (hP : ∀ R ∈ P, K R.1) (a : Angle)
    (b : ℕ) (regs : List Part) (h : Ev.blk b regs ∈ departWith Ev.op sp (blocksAgainst P a)) :
    b ∈ U ∧ ∀ R ∈ regs, K R.1 := by
  rcases AF11.SFB.sf_depart_mem sp P a _ h with ⟨ad, had, o, he, _⟩ | ⟨b', γ, he, hb⟩
  · cases he
  · obtain ⟨hb1, hb2⟩ := Ev.blk.inj he
    subst hb1; subst hb2
    refine ⟨?_, ?_⟩
    · rcases hb with ⟨x, hx, rfl⟩ | ⟨ad, had, rfl⟩
      · exact hsp.static x hx
      · obtain ⟨_, hpos, hA, _⟩ := hsp.adders ad had
        exact hA _ (AFP3.qAt_mem _ _ (by omega))
    · intro R hR
      obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hR
      exact hP R' hR'


theorem sf_lastQ_mem (R : Reg) (h : 0 < R.width) : lastQ R ∈ R.qubits := by
  unfold lastQ
  exact AFP3.qAt_mem _ _ (by unfold Reg.width at h ⊢; omega)


theorem sf_callChildK_blk (U V : List ℕ) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Reg) (sx sz : Bool)
    (hX : OneSide U V X) (hZ : OneSide U V Z) :
    ∀ e ∈ callChildK l ctrl a X Z sx sz, ∀ b regs, e = Ev.blk b regs →
      b ∈ U ++ V ∧ ∀ R ∈ regs, SideOn U V R.1 := by
  intro e he b regs hb
  unfold callChildK at he
  by_cases hw : X.width = 0 ∨ Z.width = 0
  · rw [ite_eq_left hw] at he; simp at he
  · rw [ite_eq_right hw] at he
    simp only [not_or] at hw
    have hX0 : 0 < X.width := Nat.pos_of_ne_zero hw.1
    have hZ0 : 0 < Z.width := Nat.pos_of_ne_zero hw.2
    have hXa := hX.sub
    have hZa := hZ.sub
    have hlX := sf_lastQ_mem X hX0
    have hlZ := sf_lastQ_mem Z hZ0
    have hXt : ∀ n, SideOn U V (X.qubits.take n) := fun n =>
      ⟨X.nodup.sublist (List.take_sublist _ _), by
        rcases hX with h | h
        · exact Or.inl fun q hq => h q (List.mem_of_mem_take hq)
        · exact Or.inr fun q hq => h q (List.mem_of_mem_take hq)⟩
    have hZt : ∀ n, SideOn U V (Z.qubits.take n) := fun n =>
      ⟨Z.nodup.sublist (List.take_sublist _ _), by
        rcases hZ with h | h
        · exact Or.inl fun q hq => h q (List.mem_of_mem_take hq)
        · exact Or.inr fun q hq => h q (List.mem_of_mem_take hq)⟩
    have hXs : SideOn U V X.qubits := ⟨X.nodup, hX⟩
    have hZs : SideOn U V Z.qubits := ⟨Z.nodup, hZ⟩
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | he
    · by_cases h1 : (!sx && !sz) = true
      · rw [ite_eq_left h1] at he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Ev.blk.inj hb
          refine ⟨hXa _ hlX, ?_⟩
          intro R hR; simp only [List.mem_singleton] at hR; subst hR; exact hZt _
        · obtain ⟨rfl, rfl⟩ := Ev.blk.inj hb
          refine ⟨hZa _ hlZ, ?_⟩
          intro R hR; simp only [List.mem_singleton] at hR; subst hR; exact hXt _
      · rw [ite_eq_right h1] at he
        by_cases h2 : (!sx) = true
        · rw [ite_eq_left h2] at he
          simp only [List.mem_singleton] at he; subst he
          obtain ⟨rfl, rfl⟩ := Ev.blk.inj hb
          refine ⟨hXa _ hlX, ?_⟩
          intro R hR; simp only [List.mem_singleton] at hR; subst hR; exact hZs
        · rw [ite_eq_right h2] at he
          by_cases h3 : (!sz) = true
          · rw [ite_eq_left h3] at he
            simp only [List.mem_singleton] at he; subst he
            obtain ⟨rfl, rfl⟩ := Ev.blk.inj hb
            refine ⟨hZa _ hlZ, ?_⟩
            intro R hR; simp only [List.mem_singleton] at hR; subst hR; exact hXs
          · rw [ite_eq_right h3] at he; simp at he
    · subst he; cases hb
    · subst he; cases hb


theorem sf_evalPPzK_blk (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Spec)
    (hX : AFP3.SpecOK xs X) (hZ : AFP3.SpecOK zs Z) :
    ∀ e ∈ evalPPzK l ctrl a X Z, ∀ b regs, e = Ev.blk b regs →
      b ∈ xs.qubits ++ zs.qubits ∧ ∀ R ∈ regs, SideOn xs.qubits zs.qubits R.1 := by
  intro e he b regs hb
  cases X with
  | row r L f => simp [evalPPzK] at he
  | reg X sx =>
    cases Z with
    | reg Z sz =>
      exact sf_callChildK_blk xs.qubits zs.qubits ctrl l a X Z sx sz (Or.inl hX.1) (Or.inr hZ.1) e he b regs hb
    | row r L f =>
      obtain ⟨hl, hnd, hw, hfl⟩ := hZ
      rcases hp : planRow r f with _ | rp
      · simp [evalPPzK, hp] at he
      · simp only [evalPPzK, hp] at he
        have hsp := AFP3.sidePlan_ok (xs.qubits ++ zs.qubits) L f r rp hp hl hnd (fun R hR => (hw R hR).1)
          (fun q hq => List.mem_append_right _ (hfl q hq))
        have hsp' := AFP3.sidePlan_ok zs.qubits L f r rp hp hl hnd (fun R hR => (hw R hR).1) hfl
        rcases List.mem_append.1 he with he | he
        · rcases List.mem_append.1 he with he | he
          · rcases List.mem_append.1 he with he | he
            · subst hb
              refine sf_depart_blk _ _ hsp _ (SideOn xs.qubits zs.qubits ·) ?_ _ b regs he
              intro R hR
              obtain ⟨h1, h2⟩ := sf_regsOf_good xs (.reg X sx) hX R hR
              exact ⟨h1, Or.inl h2⟩
            · simp at he; subst he; cases hb
          · exact sf_callChildK_blk xs.qubits zs.qubits ctrl l _ X _ sx false (Or.inl hX.1) (Or.inr hsp'.R)
              e he b regs hb
        · obtain ⟨o', _, he⟩ := List.mem_map.1 he
          subst he; cases hb


theorem sf_evalPPK_blk (xs zs : Reg) (ctrl : Option ℕ) (l : ℕ) (a : Angle) (X Z : Spec)
    (hX : AFP3.SpecOK xs X) (hZ : AFP3.SpecOK zs Z) :
    ∀ e ∈ evalPPK l ctrl a X Z, ∀ b regs, e = Ev.blk b regs →
      b ∈ xs.qubits ++ zs.qubits ∧ ∀ R ∈ regs, SideOn xs.qubits zs.qubits R.1 := by
  intro e he b regs hb
  have hnx := AFP3.norm_ok xs X a hX
  have hnz := AFP3.norm_ok zs Z (norm X a).2 hZ
  simp only [evalPPK] at he
  generalize (norm Z (norm X a).2) = nz at he hnz
  generalize (norm X a).1 = nx1 at he hnx
  cases nx1 with
  | reg X' sx => exact sf_evalPPzK_blk xs zs ctrl l _ _ _ hnx hnz e he b regs hb
  | row r L f =>
    obtain ⟨hl, hnd, hw, hfl⟩ := hnx
    rcases hp : planRow r f with _ | rp
    · simp [hp] at he
    · simp only [hp] at he
      have hsp := AFP3.sidePlan_ok (xs.qubits ++ zs.qubits) L f r rp hp hl hnd (fun R hR => (hw R hR).1)
        (fun q hq => List.mem_append_left _ (hfl q hq))
      have hsp' := AFP3.sidePlan_ok xs.qubits L f r rp hp hl hnd (fun R hR => (hw R hR).1) hfl
      rcases List.mem_append.1 he with he | he
      · rcases List.mem_append.1 he with he | he
        · rcases List.mem_append.1 he with he | he
          · subst hb
            refine sf_depart_blk _ _ hsp _ (SideOn xs.qubits zs.qubits ·) ?_ _ b regs he
            intro R hR
            obtain ⟨h1, h2⟩ := sf_regsOf_good zs nz.1 hnz R hR
            exact ⟨h1, Or.inr h2⟩
          · simp at he; subst he; cases hb
        · exact sf_evalPPzK_blk xs zs ctrl l _ (.reg (sidePlan L f rp).R false) _
            ⟨hsp'.R, AFP3.sidePlan_R_width xs L f r rp hp hl (fun R hR => (hw R hR).2)⟩ hnz e he b regs hb
      · obtain ⟨o', _, he⟩ := List.mem_map.1 he
        subst he; cases hb


theorem sf_nodeOpsK_ev (k W : ℕ) (pts : List Operations.Point) (c : ℕ → ℚ) (ctrl : Option ℕ)
    (phi : Angle) (xs zs : Reg) (hk : 2 ≤ k) (hW : 1 ≤ W) (hx : k * W ≤ xs.width) (hz : k * W ≤ zs.width) :
    ∀ e ∈ nodeOpsK k pts c ctrl phi xs zs W, sf_EvK xs zs ctrl e := by
  intro e he
  have hxs := limbs_struct xs k W (by omega) (by omega) hx
  have hzs := limbs_struct zs k W (by omega) (by omega) hz
  have hrow : ∀ l, (row k (pts.getD l (.int 0))).length = k := by intro l; simp [row]
  unfold nodeOpsK at he
  simp only [List.mem_flatMap, List.mem_range] at he
  obtain ⟨l, hl, he⟩ := he
  have hX : AFP3.SpecOK xs (.row (row k (pts.getD l (.int 0))) (limbs xs k W) (limbFlags k true)) :=
    ⟨by rw [hrow, hxs.1], hxs.2.2.1, fun R hR => AFP3.limbs_ok xs k W hk hW hx R hR,
      fun q hq => by rw [hxs.2.1] at hq; exact hq⟩
  have hZ : AFP3.SpecOK zs (.row (row k (pts.getD l (.int 0))) (limbs zs k W) (limbFlags k true)) :=
    ⟨by rw [hrow, hzs.1], hzs.2.2.1, fun R hR => AFP3.limbs_ok zs k W hk hW hz R hR,
      fun q hq => by rw [hzs.2.1] at hq; exact hq⟩
  cases e with
  | op o =>
    have h1 := AF15.sf_evalPPK_mem l ctrl _ _ _ o he
    exact AFP3.evalPP_ok xs zs ctrl l _ _ _ hX hZ o h1
  | blk b regs => exact sf_evalPPK_blk xs zs ctrl l _ _ _ hX hZ _ he b regs rfl
  | fl => trivial
/-! ### leaf, expansion, induction -/


def sf_S (cfg : Cfg) (ctrl : Option ℕ) (xs zs : Reg) (q : ℕ) : Prop :=
  q ∈ xs.qubits ++ zs.qubits ∨ ctrl = some q ∨ (ctrl.isSome = true ∧ q = cfg.t)


theorem sf_S_hKS (cfg : Cfg) (ctrl : Option ℕ) (xs zs : Reg) :
    ∀ q, q ∈ xs.qubits ++ zs.qubits → sf_S cfg ctrl xs zs q := fun _ h => Or.inl h


theorem sf_S_hct (cfg : Cfg) (ctrl : Option ℕ) (xs zs : Reg) :
    ∀ c, ctrl = some c → sf_S cfg ctrl xs zs c ∧ sf_S cfg ctrl xs zs cfg.t := by
  intro c h
  exact ⟨Or.inr (Or.inl h), Or.inr (Or.inr ⟨by simp [h], rfl⟩)⟩


theorem sf_OKo_mono (S S' : ℕ → Prop) (U V U' V' : List ℕ) (m : ℕ) (hS : ∀ q, S' q → S q)
    (hU : ∀ q ∈ U', q ∈ U) (hV : ∀ q ∈ V', q ∈ V) (o : KOp)
    (h : sf_OKo S' U' V' m o) : sf_OKo S U V m o := by
  intro hc
  obtain ⟨h1, h2⟩ := h hc
  refine ⟨fun q hq => hS _ (h1 q hq), fun Q s c e => ?_⟩
  obtain ⟨⟨a, b⟩, d⟩ := h2 Q s c e
  refine ⟨⟨a, ?_⟩, d⟩
  rcases b with b | b
  · exact Or.inl fun q hq => hU q (b q hq)
  · exact Or.inr fun q hq => hV q (b q hq)


theorem sf_leafOps_ok (cfg : Cfg) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) :
    ∀ o ∈ leafOps cfg ctrl phi x z,
      sf_OKo (sf_S cfg ctrl x.active z.active) x.active.qubits z.active.qubits cfg.mstar o := by
  unfold leafOps
  apply sf_realise_ok _ _ _ (sf_S_hKS cfg ctrl _ _) cfg ctrl (sf_S_hct cfg ctrl _ _)
  intro e he
  unfold leafK at he
  simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_range] at he
  rcases he with ⟨i, hi, rfl⟩ | rfl
  · refine ⟨Or.inl (List.mem_append_left _ (AFP3.qAt_mem _ _ hi)), ?_⟩
    intro R hR
    simp only [List.mem_singleton] at hR; subst hR
    exact ⟨z.active.nodup, Or.inr fun q hq => hq⟩
  · trivial


theorem sf_expandAux_ok (S : ℕ → Prop) (U V : List ℕ) (m : ℕ)
    (lc : ℕ → Option ℕ → Angle → Reg → Reg → List KOp) :
    ∀ (ops : List KOp), (∀ o ∈ ops, sf_OKo S U V m o) →
      (∀ i c θ X Z, ((c = none ∧ KOp.child θ X Z ∈ ops) ∨ (∃ c', c = some c' ∧ KOp.cchild c' θ X Z ∈ ops)) →
        ∀ o ∈ lc i c θ X Z, sf_OKo S U V m o) → ∀ i, ∀ o ∈ expandAux lc i ops, sf_OKo S U V m o := by
  intro ops
  induction ops with
  | nil => intro _ _ i o ho; simp [expandAux] at ho
  | cons o0 os ih =>
    intro hops hlc i o ho
    have hops' : ∀ o ∈ os, sf_OKo S U V m o := fun o h => hops o (List.mem_cons_of_mem _ h)
    have hlc' : ∀ i c θ X Z, ((c = none ∧ KOp.child θ X Z ∈ os) ∨ (∃ c', c = some c' ∧ KOp.cchild c' θ X Z ∈ os)) →
        ∀ o ∈ lc i c θ X Z, sf_OKo S U V m o := by
      intro i c θ X Z h
      apply hlc
      rcases h with ⟨h1, h2⟩ | ⟨c', h1, h2⟩
      · exact Or.inl ⟨h1, List.mem_cons_of_mem _ h2⟩
      · exact Or.inr ⟨c', h1, List.mem_cons_of_mem _ h2⟩
    cases o0 with
    | child θ X Z =>
      simp only [expandAux, List.mem_append] at ho
      rcases ho with h | h
      · exact hlc _ _ _ _ _ (Or.inl ⟨rfl, List.mem_cons_self⟩) o h
      · exact ih hops' hlc' _ o h
    | cchild c θ X Z =>
      simp only [expandAux, List.mem_append] at ho
      rcases ho with h | h
      · exact hlc _ _ _ _ _ (Or.inr ⟨c, rfl, List.mem_cons_self⟩) o h
      · exact ih hops' hlc' _ o h
    | cnot c t =>
      simp only [expandAux, List.mem_cons] at ho
      rcases ho with rfl | h
      · exact hops _ List.mem_cons_self
      · exact ih hops' hlc' _ o h
    | tof a b t =>
      simp only [expandAux, List.mem_cons] at ho
      rcases ho with rfl | h
      · exact hops _ List.mem_cons_self
      · exact ih hops' hlc' _ o h
    | kick q θ =>
      simp only [expandAux, List.mem_cons] at ho
      rcases ho with rfl | h
      · exact hops _ List.mem_cons_self
      · exact ih hops' hlc' _ o h
    | kreg Q sg coef =>
      simp only [expandAux, List.mem_cons] at ho
      rcases ho with rfl | h
      · exact hops _ List.mem_cons_self
      · exact ih hops' hlc' _ o h


theorem sf_lowKOps_ok (P : ShorLoweringPolicy) (hP : P.Admissible) (cfg : Cfg) (fuel : ℕ) :
    ∀ (t : ShorLoweringTree) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
      ∀ o ∈ lowKOps P cfg fuel t ctrl phi x z,
        sf_OKo (sf_S cfg ctrl x.active z.active) x.active.qubits z.active.qubits cfg.mstar o := by
  induction fuel with
  | zero => intro t ctrl phi x z; exact sf_leafOps_ok cfg ctrl phi x z
  | succ fuel ih =>
    intro t ctrl phi x z
    rw [lowKOps]
    rcases hpk : pick P t x z with _ | ⟨T, ch⟩
    · exact sf_leafOps_ok cfg ctrl phi x z
    · dsimp only
      obtain ⟨hT, hsh⟩ := AF15.sf_pick_hyps P t x z T ch hP hpk
      obtain ⟨hk, hW, hx, hz⟩ := AFP3.shaveable_hyp T x z hsh
      have hev := sf_nodeOpsK_ev T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) ctrl phi x.active z.active
        hk hW hx hz
      have hops := sf_realise_ok _ _ _ (sf_S_hKS cfg ctrl x.active z.active) cfg ctrl (sf_S_hct cfg ctrl _ _) _
        (fun e he => sf_EvK_to_OK _ _ ctrl _ (sf_S_hKS cfg ctrl x.active z.active) e (hev e he))
      have hchk := AF15.sf_nodeOpsK_child_ok T.k (phaseLimbWidth x z T.k) T.pts (weight T x z) ctrl phi
        x.active z.active hk hW hx hz
      refine sf_expandAux_ok _ _ _ _ _ _ hops ?_ 0
      intro i c θ X Z hmem o ho
      have hX : ∀ θ X Z, KOp.child θ X Z ∈ realise cfg ctrl (nodeOpsK T.k T.pts (weight T x z) ctrl phi x.active
          z.active (phaseLimbWidth x z T.k)) → (∀ q ∈ X.qubits, q ∈ x.active.qubits) ∧
            (∀ q ∈ Z.qubits, q ∈ z.active.qubits) := by
        intro θ X Z h
        obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg ctrl _ _ h).1 θ X Z rfl
        exact (hchk _ hl l θ X Z).1 rfl
      have hC : ∀ c θ X Z, KOp.cchild c θ X Z ∈ realise cfg ctrl (nodeOpsK T.k T.pts (weight T x z) ctrl phi
          x.active z.active (phaseLimbWidth x z T.k)) → ctrl = some c ∧ (∀ q ∈ X.qubits, q ∈ x.active.qubits) ∧
            (∀ q ∈ Z.qubits, q ∈ z.active.qubits) := by
        intro c θ X Z h
        obtain ⟨l, hl⟩ := (AF15.sf_realise_child_src cfg ctrl _ _ h).2 c θ X Z rfl
        exact (hchk _ hl l θ X Z).2 c rfl
      have hmono : ∀ (c : Option ℕ) (X Z : Reg), (c = none ∨ c = ctrl) →
          (∀ q ∈ X.qubits, q ∈ x.active.qubits) → (∀ q ∈ Z.qubits, q ∈ z.active.qubits) →
          ∀ o, sf_OKo (sf_S cfg c X Z) X.qubits Z.qubits cfg.mstar o →
            sf_OKo (sf_S cfg ctrl x.active z.active) x.active.qubits z.active.qubits
              cfg.mstar o := by
        intro c X Z hc hX hZ o h
        refine sf_OKo_mono _ _ _ _ _ _ _ ?_ ?_ ?_ o h
        · intro q hq
          rcases hq with hq | hq | ⟨h1, h2⟩
          · rcases List.mem_append.1 hq with hq | hq
            · exact Or.inl (List.mem_append_left _ (hX q hq))
            · exact Or.inl (List.mem_append_right _ (hZ q hq))
          · rcases hc with rfl | rfl
            · simp at hq
            · exact Or.inr (Or.inl hq)
          · rcases hc with rfl | rfl
            · simp at h1
            · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact hX
        · exact hZ
      rcases hmem with ⟨rfl, h⟩ | ⟨c', rfl, h⟩
      · obtain ⟨h1, h2⟩ := hX θ X Z h
        split_ifs at ho with hlt
        · exact hmono none X Z (Or.inl rfl) h1 h2 o (ih _ none θ (ExtReg.ofReg X) (ExtReg.ofReg Z) o ho)
        · exact hmono none X Z (Or.inl rfl) h1 h2 o (sf_leafOps_ok cfg none θ (ExtReg.ofReg X) (ExtReg.ofReg Z) o ho)
      · obtain ⟨h0, h1, h2⟩ := hC c' θ X Z h
        split_ifs at ho with hlt
        · exact hmono (some c') X Z (Or.inr h0.symm) h1 h2 o
            (ih _ (some c') θ (ExtReg.ofReg X) (ExtReg.ofReg Z) o ho)
        · exact hmono (some c') X Z (Or.inr h0.symm) h1 h2 o
            (sf_leafOps_ok cfg (some c') θ (ExtReg.ofReg X) (ExtReg.ofReg Z) o ho)

/-! ### skeleton statements -/


theorem sf_S_iff (cfg : Cfg) (ctrl : Option ℕ) (xs zs : Reg) (q : ℕ) :
    sf_S cfg ctrl xs zs q ↔ q ∈ sf_XZA ctrl cfg xs zs := by
  cases ctrl with
  | none => simp [sf_S, sf_XZA]
  | some c =>
    simp only [sf_S, sf_XZA, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Option.isSome_some,
      true_and, Option.some.injEq]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)


theorem sf_prodOps_ok (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg)
    (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) :
    ∀ o ∈ prodOps P t cfg ctrl phi x z, o.isChild = false ∧
      sf_OKo (sf_S cfg ctrl x.active z.active) x.active.qubits z.active.qubits cfg.mstar o := by
  intro o ho
  unfold prodOps at ho
  exact ⟨AF15.sf_lowKOps_childfree P cfg _ t ctrl phi x z o ho, sf_lowKOps_ok P hP cfg _ t ctrl phi x z o ho⟩


theorem sf_N5c_prodOps_names (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg)
    (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) :
    ∀ o ∈ prodOps P t cfg ctrl phi x z, sf_Names ctrl cfg x.active z.active o := by
  intro o ho
  obtain ⟨hc, h⟩ := sf_prodOps_ok P hP t cfg ctrl phi x z o ho
  obtain ⟨h1, h2⟩ := h hc
  cases o with
  | cnot c t =>
    exact ⟨(sf_S_iff _ _ _ _ _).1 (h1 c (by simp [KOp.qubits])), (sf_S_iff _ _ _ _ _).1 (h1 t (by simp [KOp.qubits]))⟩
  | tof a b t =>
    exact ⟨(sf_S_iff _ _ _ _ _).1 (h1 a (by simp [KOp.qubits])), (sf_S_iff _ _ _ _ _).1 (h1 b (by simp [KOp.qubits])),
      (sf_S_iff _ _ _ _ _).1 (h1 t (by simp [KOp.qubits]))⟩
  | kick q θ => exact (sf_S_iff _ _ _ _ _).1 (h1 q (by simp [KOp.qubits]))
  | kreg Q s c => exact (h2 Q s c rfl).1
  | child θ X Z => simp [KOp.isChild] at hc
  | cchild c θ X Z => simp [KOp.isChild] at hc



theorem sf_N5c_lowKOps_names (P : ShorLoweringPolicy) (hP : P.Admissible) (cfg : Cfg) :
    ∀ (fuel : ℕ) (t : ShorLoweringTree) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg),
      ∀ o ∈ lowKOps P cfg fuel t ctrl phi x z, sf_Names ctrl cfg x.active z.active o := by
  intro fuel t ctrl phi x z o ho
  have hc := AF15.sf_lowKOps_childfree P cfg fuel t ctrl phi x z o ho
  obtain ⟨h1, h2⟩ := sf_lowKOps_ok P hP cfg fuel t ctrl phi x z o ho hc
  cases o with
  | cnot c t =>
    exact ⟨(sf_S_iff _ _ _ _ _).1 (h1 c (by simp [KOp.qubits])), (sf_S_iff _ _ _ _ _).1 (h1 t (by simp [KOp.qubits]))⟩
  | tof a b t =>
    exact ⟨(sf_S_iff _ _ _ _ _).1 (h1 a (by simp [KOp.qubits])), (sf_S_iff _ _ _ _ _).1 (h1 b (by simp [KOp.qubits])),
      (sf_S_iff _ _ _ _ _).1 (h1 t (by simp [KOp.qubits]))⟩
  | kick q θ => exact (sf_S_iff _ _ _ _ _).1 (h1 q (by simp [KOp.qubits]))
  | kreg Q s c => exact (h2 Q s c rfl).1
  | child θ X Z => simp [KOp.isChild] at hc
  | cchild c θ X Z => simp [KOp.isChild] at hc














theorem sf_N6_prodOps (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (p : KParams)
    (tc : ℕ) (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) (hw : B2uWidthsOK .b2u x.width z.width) :
    ∀ o ∈ prodOps P t (Form.b2u.config p tc) ctrl phi x z, ∀ (Q : List ℕ) (s : Bool) (c : ℚ), o ≠ .kreg Q s c := by
  intro o ho Q s c e
  subst e
  obtain ⟨hc, h⟩ := sf_prodOps_ok P hP t (Form.b2u.config p tc) ctrl phi x z _ ho
  obtain ⟨⟨hnd, hside⟩, hm⟩ := (h hc).2 Q s c rfl
  have hm' : bigMstar ≤ Q.length := hm
  obtain ⟨hwx, hwz⟩ := hw rfl
  have hxl : x.active.qubits.length = x.width := by simp [ExtReg.width, regSize, Reg.width]
  have hzl : z.active.qubits.length = z.width := by simp [ExtReg.width, regSize, Reg.width]
  rcases hside with hU | hV
  · have := (List.Nodup.subperm hnd (fun q hq => hU q hq)).length_le
    omega
  · have := (List.Nodup.subperm hnd (fun q hq => hV q hq)).length_le
    omega


theorem sf_inner_sub (R : Reg) (g : LowGate) : g.usedQubits ⊆ (inWindow R g).usedQubits := by
  unfold inWindow
  split_ifs
  · exact subset_rfl
  · intro q hq; simp [LowGate.usedQubits, hq]


theorem sf_window_sub (R : Reg) (g : LowGate) : (inWindow R g).usedQubits ⊆ regQubitSet R ∪ g.usedQubits := by
  unfold inWindow
  split_ifs
  · exact Finset.subset_union_right
  · intro q hq
    simp [LowGate.usedQubits, windowReg, ExtReg.withReserve, regQubitSet] at hq ⊢
    rcases hq with hq | hq
    · left
      unfold extRegGrowQubits at hq
      simp [ExtReg.grow, ExtReg.newBits, Reg.append, Reg.empty] at hq
      exact List.mem_of_mem_take hq
    · exact Or.inr hq


theorem sf_mstar_pos (p : KParams) (f : Form) : 0 < f.mstar p := by
  have key : ∀ (l : List ℕ) (pr : ℕ → Bool), (∀ x ∈ l, 0 < x) → 0 < (l.find? pr).getD bigMstar := by
    intro l pr hl
    cases h : l.find? pr with
    | none => simp [bigMstar]
    | some m => simpa using hl m (List.mem_of_find?_eq_some h)
  cases f with
  | b2u => show 0 < bigMstar; unfold bigMstar; positivity
  | b3 => show 0 < bigMstar; unfold bigMstar; positivity
  | b2r k =>
    cases k with
    | zero =>
      show 0 < mstarFor p
      unfold mstarFor
      exact key _ _ (by intro x hx; simp at hx; omega)
    | succ k => show 0 < k + 1; omega


theorem sf_N7_opsSupp (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (f : Form)
    (p : KParams) (lay : KLayout) (phi : Angle) (x z : ExtReg) (hf : f ≠ .b3) (hfit : LayoutFits f p lay)
    (hw : B2uWidthsOK f x.width z.width) (_hApart : Apart lay none x z) :
    sf_OpsSupp p lay (regQubitSet x.active ∪ regQubitSet z.active ∪ regQubitSet lay.cat)
      (prodOps P t (f.config p lay.t) none phi x z) := by
  intro o ho
  obtain ⟨hc, h⟩ := sf_prodOps_ok P hP t (f.config p lay.t) none phi x z o ho
  obtain ⟨h1, h2⟩ := h hc
  have hL : ∀ q, sf_S (f.config p lay.t) none x.active z.active q →
      q ∈ regQubitSet x.active ∪ regQubitSet z.active ∪ regQubitSet lay.cat := by
    intro q hq
    simp [sf_S] at hq
    simp [regQubitSet]
    tauto
  obtain ⟨hW, hdisj, hs⟩ := hfit
  have hsite : 4 ≤ p.W ∧ p.W - 3 ≤ lay.cat.width ∧ p.W - 3 ≤ lay.car.width := by
    cases f with
    | b3 => exact absurd rfl hf
    | b2u =>
      have hs' : lay.cat.width = p.W - 3 ∧ p.W - 3 ≤ lay.car.width := hs
      exact ⟨hW, by omega, hs'.2⟩
    | b2r k =>
      have hs' : lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width := hs
      exact ⟨hW, by omega, by omega⟩
  have hreg : ∀ Q s c, KOp.kreg Q s c ∈ prodOps P t (f.config p lay.t) none phi x z →
      0 < Q.length ∧ p.W ≤ lay.cat.width ∧ p.W - 2 ≤ lay.car.width := by
    intro Q s c hmem
    obtain ⟨hc', h'⟩ := sf_prodOps_ok P hP t (f.config p lay.t) none phi x z _ hmem
    have hm := ((h' hc').2 Q s c rfl).2
    have hpos := sf_mstar_pos p f
    have hm' : f.mstar p ≤ Q.length := hm
    refine ⟨by omega, ?_⟩
    cases f with
    | b3 => exact absurd rfl hf
    | b2u => exact absurd hmem (fun hh => sf_N6_prodOps P hP t p lay.t none phi x z hw _ hh Q s c rfl)
    | b2r k =>
      have hs' : lay.cat.width = p.W ∧ p.W - 2 ≤ lay.car.width := hs
      exact ⟨hs'.1.ge, hs'.2⟩
  cases o with
  | cnot c t' => exact ⟨hL _ (h1 c (by simp [KOp.qubits])), hL _ (h1 t' (by simp [KOp.qubits]))⟩
  | tof a b t' =>
    exact ⟨hL _ (h1 a (by simp [KOp.qubits])), hL _ (h1 b (by simp [KOp.qubits])),
      hL _ (h1 t' (by simp [KOp.qubits]))⟩
  | kick q θ =>
    have hq := hL q (h1 q (by simp [KOp.qubits]))
    have := sf_N2b_site p lay q θ hsite.1 hsite.2.1 hsite.2.2
    rw [sf_lowKick_gadget] at this
    show (sf_kickBody p lay q θ).usedQubits ⊆ _
    intro y hy
    have hy' := this (sf_inner_sub _ _ hy)
    simp only [Finset.mem_union, Finset.mem_singleton] at hq hy' ⊢
    rcases hy' with ((h | h) | h)
    · subst h; exact Or.inl hq
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  | kreg Q s c =>
    obtain ⟨hs0, hcat, hcar⟩ := hreg Q s c ho
    obtain ⟨⟨hnd, hside⟩, _⟩ := h2 Q s c rfl
    have := sf_N2b_reg p lay Q s c hW hcat hcar hs0
    rw [sf_lowKreg_gadget] at this
    show (sf_kregBody p lay Q s c).usedQubits ⊆ _
    intro y hy
    have hy' := this (sf_inner_sub _ _ hy)
    simp only [Finset.mem_union, List.mem_toFinset, regQubitSet] at hy' ⊢
    rcases hy' with (h | h) | h
    · rcases hside with hU | hV
      · exact Or.inl (Or.inl (Or.inl (hU y h)))
      · exact Or.inl (Or.inl (Or.inr (hV y h)))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  | child θ X Z => trivial
  | cchild c θ X Z => trivial


theorem sf_N7_support_weak (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (f : Form)
    (p : KParams) (lay : KLayout) (phi : Angle) (x z : ExtReg) (_hf : f ≠ .b3) :
    ∀ o ∈ prodOps P t (f.config p lay.t) none phi x z,
      (lowPrim (.gadget p lay) o).usedQubits ⊆
        regQubitSet x.active ∪ regQubitSet z.active ∪ regQubitSet lay.cat ∪ regQubitSet lay.car ∪ {0} := by
  intro o ho
  obtain ⟨hc, h⟩ := sf_prodOps_ok P hP t (f.config p lay.t) none phi x z o ho
  obtain ⟨h1, h2⟩ := h hc
  have hL : ∀ q, sf_S (f.config p lay.t) none x.active z.active q →
      q ∈ regQubitSet x.active ∪ regQubitSet z.active ∪ regQubitSet lay.cat ∪ regQubitSet lay.car ∪ {0} := by
    intro q hq
    simp [sf_S] at hq
    simp [regQubitSet]
    tauto
  cases o with
  | cnot c t' =>
    intro y hy
    simp only [lowPrim, LowGate.usedQubits, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy
    · rw [hy]; exact hL _ (h1 c (by simp [KOp.qubits]))
    · rw [hy]; exact hL _ (h1 t' (by simp [KOp.qubits]))
  | tof a b t' =>
    intro y hy
    simp only [lowPrim, LowGate.usedQubits, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with hy | hy | hy
    · rw [hy]; exact hL _ (h1 a (by simp [KOp.qubits]))
    · rw [hy]; exact hL _ (h1 b (by simp [KOp.qubits]))
    · rw [hy]; exact hL _ (h1 t' (by simp [KOp.qubits]))
  | kick q θ =>
    have hq := hL q (h1 q (by simp [KOp.qubits]))
    intro y hy
    have h3 := sf_window_sub _ _ hy
    have h4 := sf_N2a_site p.W q (Kick.kConst (θ / 2) p.W 0) lay.cat.qubits lay.car.qubits
    have hq' := hq
    simp only [regQubitSet, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at h3 hq' ⊢
    rcases h3 with h3 | h3
    · exact Or.inl (Or.inr h3)
    · have h5 := h4 h3
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at h5
      rcases h5 with ((h5 | h5) | h5) | h5
      · subst h5; exact hq'
      · exact Or.inl (Or.inl (Or.inr h5))
      · exact Or.inl (Or.inr h5)
      · exact Or.inr h5
  | kreg Q s c =>
    obtain ⟨⟨hnd, hside⟩, _⟩ := h2 Q s c rfl
    intro y hy
    have h3 := sf_window_sub _ _ hy
    have h4 := sf_N2a_reg Q s (Kick.rowsOfK (Kick.kConst (c / 2) p.W (p.G Q.length s)) p.W (p.G Q.length s)) p.W (p.G Q.length s) lay.cat.qubits lay.car.qubits
    simp only [regQubitSet, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at h3 ⊢
    rcases h3 with h3 | h3
    · exact Or.inl (Or.inr h3)
    · have h5 := h4 h3
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at h5
      rcases h5 with ((h5 | h5) | h5) | h5
      · rcases hside with hU | hV
        · exact Or.inl (Or.inl (Or.inl (Or.inl (hU y h5))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (hV y h5))))
      · exact Or.inl (Or.inl (Or.inr h5))
      · exact Or.inl (Or.inr h5)
      · exact Or.inr h5
  | child θ X Z => simp [KOp.isChild] at hc
  | cchild c θ X Z => simp [KOp.isChild] at hc


theorem sf_svalAux_zero (s : ℕ → Bool) (w : ℕ) (qs : List ℕ) (h : ∀ q ∈ qs, s q = false) :
    ∀ i, svalAux s w i qs = 0 := by
  induction qs with
  | nil => intro i; simp [svalAux]
  | cons q qs ih =>
    intro i
    simp only [svalAux]
    rw [h q (by simp), ih (fun q hq => h q (by simp [hq]))]
    simp


theorem sf_run_phase (ops : List KOp)
    (h : ∀ o ∈ ops, (∃ c t, o = .cnot c t) ∨ (∃ a b t, o = .tof a b t)) :
    ∀ (st : (ℕ → Bool) × ℚ),
      (ops.foldl (stepOn id flip id fun _ _ coef v => coef * (v : ℚ)) st).2 = st.2 := by
  induction ops with
  | nil => intro st; rfl
  | cons o ops ih =>
    intro st
    simp only [List.foldl_cons]
    rw [ih (fun o ho => h o (by simp [ho]))]
    rcases h o (by simp) with ⟨c, t, rfl⟩ | ⟨a, b, t, rfl⟩
    · simp only [stepOn]
    · simp only [stepOn]


theorem sf_sval_one (e : ExtReg) (s : ℕ → Bool) (e0 : ℕ) (es : List ℕ)
    (hl : e.active.qubits = e0 :: es) (hw : 1 < e.width) (h0 : s e0 = true)
    (hes : ∀ q ∈ es, s q = false) : sval e s = 1 := by
  unfold sval
  rw [hl]
  simp only [svalAux]
  rw [sf_svalAux_zero s _ es hes, ite_eq_left h0]
  unfold bitWeight
  rw [ite_eq_right (by omega)]
  simp


theorem sf_ext_cons (e : ExtReg) (hw : 1 < e.width) : ∃ e0 es, e.active.qubits = e0 :: es := by
  have hx : 1 < e.active.qubits.length := hw
  cases h : e.active.qubits with
  | nil => simp [h] at hx
  | cons a l => exact ⟨a, l, rfl⟩


theorem sf_N9_prodOps (P : ShorLoweringPolicy) (hP : P.Admissible) (t : ShorLoweringTree) (cfg : Cfg)
    (ctrl : Option ℕ) (phi : Angle) (x z : ExtReg) (hh : ProdHyps cfg ctrl x z) (hphi : phi ≠ 0)
    (hx : 1 < x.width) (hz : 1 < z.width) :
    ∃ o ∈ prodOps P t cfg ctrl phi x z, sf_isKick o := by
  by_contra hno
  push Not at hno
  have hcf := AF15.sf_lowKOps_childfree P cfg (phaseInputSize x z + 1) t ctrl phi x z
  have hcn : ∀ o ∈ prodOps P t cfg ctrl phi x z,
      (∃ c t, o = .cnot c t) ∨ (∃ a b t, o = .tof a b t) := by
    intro o ho
    have h1 := hcf o ho
    have h2 := hno o ho
    cases o with
    | cnot c t => exact Or.inl ⟨c, t, rfl⟩
    | tof a b t => exact Or.inr ⟨a, b, t, rfl⟩
    | kick q θ => exact absurd trivial h2
    | kreg Q s c => exact absurd trivial h2
    | child θ X Z => simp [KOp.isChild] at h1
    | cchild c θ X Z => simp [KOp.isChild] at h1
  obtain ⟨x0, xs, hxl⟩ := sf_ext_cons x hx
  obtain ⟨z0, zs, hzl⟩ := sf_ext_cons z hz
  have hx0 : x0 ∈ x.ownedQubits := by
    unfold ExtReg.ownedQubits; rw [hxl]; simp
  have hz0 : z0 ∈ z.ownedQubits := by
    unfold ExtReg.ownedQubits; rw [hzl]; simp
  have hdis := hh.1
  rw [ExtReg.OwnedDisjoint, List.disjoint_left] at hdis
  have hxz : x0 ≠ z0 := fun h => hdis hx0 (h ▸ hz0)
  have hctrl := hh.2.1
  set s : ℕ → Bool := fun q => decide (q = x0 ∨ q = z0 ∨ ctrl = some q) with hs
  have hxo : ∀ q ∈ xs, q ∈ x.ownedQubits := by
    intro q hq; unfold ExtReg.ownedQubits; rw [hxl]; simp [hq]
  have hzo : ∀ q ∈ zs, q ∈ z.ownedQubits := by
    intro q hq; unfold ExtReg.ownedQubits; rw [hzl]; simp [hq]
  have hct : s cfg.t = false := by
    simp only [hs, decide_eq_false_iff_not]
    rintro (h | h | h)
    · exact hh.2.2.1 (h ▸ hx0)
    · exact hh.2.2.2 (h ▸ hz0)
    · exact (hctrl _ h).2.2 rfl
  have hrun := AF.prodOps_run P t cfg ctrl phi x z hP hh s hct
  have hall : ctrl.all s = true := by
    cases ctrl with
    | none => rfl
    | some c => simp [hs, Option.all]
  have hph := sf_run_phase _ hcn (s, 0)
  have hx1 : sval x s = 1 := by
    apply sf_sval_one x s x0 xs hxl hx (by simp [hs])
    intro q hq
    have hqn : q ≠ x0 := by
      have := x.active.nodup
      rw [hxl] at this
      exact fun h => (List.nodup_cons.mp this).1 (h ▸ hq)
    have hqz : q ≠ z0 := fun h => hdis (hxo q hq) (h ▸ hz0)
    have hqc : ctrl ≠ some q := fun h => (hctrl q h).1 (hxo q hq)
    simp [hs, hqn, hqz, hqc]
  have hz1 : sval z s = 1 := by
    apply sf_sval_one z s z0 zs hzl hz (by simp [hs])
    intro q hq
    have hqn : q ≠ z0 := by
      have := z.active.nodup
      rw [hzl] at this
      exact fun h => (List.nodup_cons.mp this).1 (h ▸ hq)
    have hqx : q ≠ x0 := fun h => hdis hx0 (h ▸ hzo q hq)
    have hqc : ctrl ≠ some q := fun h => (hctrl q h).2.1 (hzo q hq)
    simp [hs, hqn, hqx, hqc]
  have : (KickForm.run (prodOps P t cfg ctrl phi x z) s).2 = phi := by
    rw [hrun]; simp [hall, hx1, hz1]
  have h0 : (KickForm.run (prodOps P t cfg ctrl phi x z) s).2 = 0 := by
    unfold KickForm.run runOn
    simpa using hph
  exact hphi (this.symm.trans h0)


theorem sf_foldl_mem {α : Type} (f : Option α → α → Option α) (hf : ∀ b a, f b a = some a ∨ f b a = b) :
    ∀ (l : List α) (init : Option α) (e : α), l.foldl f init = some e → init = some e ∨ e ∈ l := by
  intro l
  induction l with
  | nil => intro init e h; exact Or.inl h
  | cons a l ih =>
    intro init e h
    simp only [List.foldl_cons] at h
    rcases ih _ _ h with h1 | h1
    · rcases hf init a with h2 | h2
      · rw [h2] at h1; right; simp at h1; simp [h1]
      · rw [h2] at h1; exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)


theorem sf_chooseB2r_W (cen : ℕ → KCensus) (declared : Option ℕ) (claim : ℚ) (p : KParams) (ms : ℕ)
    (h : chooseB2r cen declared claim = some (p, ms)) : 4 ≤ p.W := by
  unfold chooseB2r at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e, he, hpe⟩ := h
  rcases sf_foldl_mem _ (fun b a => by
      cases b with
        | none => simp
        | some b => by_cases c : a.2.2 < b.2.2 <;> simp [c]) _ _ _ he with h1 | h1
  · simp at h1
  · simp only [List.mem_filterMap] at h1
    obtain ⟨g, hg, hs⟩ := h1
    obtain ⟨a, ha, hs2⟩ := List.exists_of_findSome?_eq_some hs
    have ha1 := ha
    have ha2 := hs2
    have hpa : e.1 = a.1 := by
      split_ifs at ha2 with hc
      · simp at ha2; rw [← ha2]
    have hW : 4 ≤ a.1.W := by
      have := List.mem_of_mem_filter ha1
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at this
      obtain ⟨g, hg, i, hi, hgi⟩ := this
      rw [← hgi]; simp
    have : p = e.1 := by simp at hpe; exact hpe.1.symm
    rw [this, hpa]; exact hW



theorem sf_chooseB2u_W (S : ℕ) (claim : ℚ) (b : ℕ) (h : chooseB2u S claim = some b) : 4 ≤ b := by
  unfold chooseB2u at h
  have := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at this
  obtain ⟨i, _, rfl⟩ := this
  omega


theorem sf_ppKick_shape (P : ShorLoweringPolicy) (t : ShorLoweringTree) (prim : PrimitiveSynthesis)
    (l : PhaseLeaf) (n : ℕ) (k : KickDoc.PPKick) (p : KParams)
    (h : KickDoc.ppKick P t prim l n = some k) (hp : k.p = some p) :
    4 ≤ p.W ∧ ∃ catW carW : ℕ,
      k.lay = KLayout.above (2 * n) catW carW none ∧ k.Q = 2 * n + catW + carW ∧
      ((k.form = .b2u ∧ catW = p.W - 3 ∧ carW = p.W - 3) ∨
       (∃ ms, k.form = .b2r ms ∧ catW = p.W ∧ (carW = p.W - 3 ∨ carW = p.W - 2))) := by
  unfold KickDoc.ppKick at h
  split at h
  · simp at h
  · have h' := Option.some.inj h
    subst h'
    simp at hp
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    simp only [Option.some.injEq] at hp
    subst hp
    have := sf_chooseB2u_W _ _ _ hb
    exact ⟨this, b - 3, b - 3, rfl, by show 2 * n + 2 * (b - 3) = _; omega, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨p', ms⟩, hc, rfl⟩ := h
    simp only [Option.some.injEq] at hp
    subst hp
    have := sf_chooseB2r_W _ _ _ _ _ hc
    refine ⟨this, p'.W, _, rfl, rfl, Or.inr ⟨ms, rfl, rfl, ?_⟩⟩
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl



theorem sf_N10_ppKick (P : ShorLoweringPolicy) (prim : PrimitiveSynthesis) (l : PhaseLeaf)
    (k : KickDoc.PPKick) (p : KParams) (hk : KickDoc.ppKick P .bands prim l 2048 = some k)
    (hp : k.p = some p) :
    4 ≤ p.W ∧
      k.lay = KLayout.above (2 * 2048) k.lay.cat.width k.lay.car.width none ∧
      k.Q = 2 * 2048 + k.lay.cat.width + k.lay.car.width ∧
      ((k.form = .b2u ∧ k.lay.cat.width = p.W - 3 ∧ k.lay.car.width = p.W - 3) ∨
       (∃ ms, k.form = .b2r ms ∧ k.lay.cat.width = p.W ∧
          (k.lay.car.width = p.W - 3 ∨ k.lay.car.width = p.W - 2))) := by
  obtain ⟨hW, catW, carW, hlay, hQ, hform⟩ := sf_ppKick_shape P .bands prim l 2048 k p hk hp
  have hc1 : k.lay.cat.width = catW := by rw [hlay]; simp [KLayout.above, Reg.width, Reg.interval]
  have hc2 : k.lay.car.width = carW := by rw [hlay]; simp [KLayout.above, Reg.width, Reg.interval]
  rw [hc1, hc2]
  exact ⟨hW, hlay, hQ, hform⟩


/-! ## Conditional assembly -/


theorem sf_card_L (x z : ExtReg) (cat : Reg) :
    (regQubitSet x.active ∪ regQubitSet z.active ∪ regQubitSet cat).card ≤
      x.width + z.width + cat.width := by
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  rw [card_regQubitSet, card_regQubitSet, card_regQubitSet]
  exact le_refl _


/-- N8 = thm:pp, conditional on `sf_N7_opsSupp` and `sf_opsLow_gadget_fwd`. -/
theorem sf_N8 : Shor.AF.KickLower.PPKickPeakStmt := by
  intro P t f p lay phi x z hP hf hfit hB hH hA
  have hr : f.realisation p lay = .gadget p lay := by
    cases f <;> first | rfl | exact absurd rfl hf
  rw [hr]
  have hw : 0 < lay.car.width := by
    obtain ⟨h4, _, h3⟩ := hfit
    cases f with
    | b2u => simp only at h3; omega
    | b3 => exact absurd rfl hf
    | b2r ms => simp only at h3; omega
  have hd : _root_.Disjoint (regQubitSet lay.car)
      (regQubitSet x.active ∪ regQubitSet z.active ∪ regQubitSet lay.cat) := by
    rw [Finset.disjoint_left]
    intro q hq hqL
    rw [mem_regQubitSet] at hq
    simp only [Finset.mem_union, mem_regQubitSet] at hqL
    rcases hqL with (h | h) | h
    · exact (hA q (Or.inl (by unfold ExtReg.ownedQubits; exact List.mem_append_left _ h))).2 hq
    · exact (hA q (Or.inr (Or.inl (by unfold ExtReg.ownedQubits; exact List.mem_append_left _ h)))).2 hq
    · exact (List.disjoint_left.mp hfit.2.1 h) hq
  have hs := sf_N7_opsSupp P hP t f p lay phi x z hf hfit hB hA
  have h1 := (sf_opsLow_gadget_fwd P.negation p lay _ _ hw hd hs).2.1
  have h2 := sf_card_L x z lay.cat
  unfold LowGate.peakQubitsFor lowerPhaseProductK
  omega

/-! ## N11 -/


theorem sf_mem_interval {lo n q : ℕ} : q ∈ (Reg.interval lo n).qubits ↔ lo ≤ q ∧ q < lo + n := by
  simp only [Reg.interval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨q - lo, by omega, by omega⟩


theorem sf_width_interval (lo n : ℕ) : (Reg.interval lo n).width = n := by
  simp [Reg.width, Reg.interval]


theorem sf_cfg_t (f : Form) (p : KParams) (t : ℕ) : (f.config p t).t = t := by
  cases f <;> rfl


theorem sf_N11 : Shor.AF.KickCert.PPKick2048Stmt := by
  intro prim l k p hk hp
  have hP := PolicySubmission.Policies.AfPp2048.admissible
  generalize hPP : PolicySubmission.Policies.AfPp2048.policy.policy = P at hP hk ⊢
  obtain ⟨hW4, catW, carW, hlay, hQ, hform⟩ := sf_ppKick_shape P .bands prim l 2048 k p hk hp
  have hcat : k.lay.cat = Reg.interval 4096 catW := by rw [hlay]; simp [KLayout.above]
  have hcar : k.lay.car = Reg.interval (4096 + catW) carW := by rw [hlay]; simp [KLayout.above]
  have ht : k.lay.t = 4096 + catW + carW := by rw [hlay]; simp [KLayout.above]
  have hcw : 1 ≤ carW := by rcases hform with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ <;> omega
  have hr : k.form.realisation p k.lay = .gadget p k.lay := by
    rcases hform with ⟨hf, _⟩ | ⟨ms, hf, _⟩ <;> rw [hf] <;> rfl
  rw [hr]
  set x := ExtReg.ofReg (Reg.interval 0 2048) with hx
  set z := ExtReg.ofReg (Reg.interval 2048 2048) with hz
  set cfg := k.form.config p k.lay.t with hcfg
  have hcfgt : cfg.t = 4096 + catW + carW := by rw [hcfg, sf_cfg_t, ht]
  have hxw : 1 < x.width := by
    show 1 < regSize (Reg.interval 0 2048)
    simp [regSize, sf_width_interval]
  have hzw : 1 < z.width := by
    show 1 < regSize (Reg.interval 2048 2048)
    simp [regSize, sf_width_interval]
  have hH : ProdHyps cfg none x z := by
    refine ⟨?_, by intro c hc; simp at hc, ?_, ?_⟩
    · rw [ExtReg.OwnedDisjoint, List.disjoint_left]
      intro q hq1 hq2
      simp only [ExtReg.ownedQubits, hx, hz, ExtReg.ofReg, Reg.empty, List.append_nil] at hq1 hq2
      rw [sf_mem_interval] at hq1 hq2
      omega
    · simp only [ExtReg.ownedQubits, hx, ExtReg.ofReg, Reg.empty, List.append_nil]
      rw [sf_mem_interval]; omega
    · simp only [ExtReg.ownedQubits, hz, ExtReg.ofReg, Reg.empty, List.append_nil]
      rw [sf_mem_interval]; omega
  have hex := sf_N9_prodOps P hP .bands cfg none (1 / 3) x z hH (by norm_num) hxw hzw
  have hnames := sf_N5c_prodOps_names P hP .bands cfg none (1 / 3) x z
  set L : Finset ℕ := regQubitSet (Reg.interval 0 4096) ∪ regQubitSet k.lay.cat with hL
  have hAin : ∀ q, q ∈ x.active.qubits ∨ q ∈ z.active.qubits → q ∈ regQubitSet (Reg.interval 0 4096) := by
    intro q hq
    rw [mem_regQubitSet, sf_mem_interval]
    simp only [hx, hz, ExtReg.ofReg, sf_mem_interval] at hq
    omega
  have hXZ : ∀ q, q ∈ sf_XZA none cfg x.active z.active → q ∈ L := by
    intro q hq
    simp only [sf_XZA, List.append_nil, List.mem_append] at hq
    exact Finset.mem_union_left _ (hAin q hq)
  have h0 : 0 ∈ L := by
    apply Finset.mem_union_left
    rw [mem_regQubitSet, sf_mem_interval]; omega
  have hw : 0 < k.lay.car.width := by rw [hcar, sf_width_interval]; omega
  have hd : _root_.Disjoint (regQubitSet k.lay.car) L := by
    rw [Finset.disjoint_left]
    intro q hq hqL
    rw [mem_regQubitSet, hcar, sf_mem_interval] at hq
    simp only [hL, Finset.mem_union, mem_regQubitSet, hcat, sf_mem_interval] at hqL
    omega
  have hLc : L.card = 4096 + catW := by
    have hdj : _root_.Disjoint (regQubitSet (Reg.interval 0 4096)) (regQubitSet k.lay.cat) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      rw [mem_regQubitSet, sf_mem_interval] at h1
      rw [mem_regQubitSet, hcat, sf_mem_interval] at h2
      omega
    rw [hL, Finset.card_union_of_disjoint hdj, card_regQubitSet, card_regQubitSet]
    simp only [regSize, sf_width_interval, hcat]
  have hcatL : ∀ y, y ∈ k.lay.cat.qubits → y ∈ L := fun y hy =>
    Finset.mem_union_right _ (mem_regQubitSet.mpr hy)
  have hS : ∀ o ∈ prodOps P .bands cfg none (1 / 3) x z, sf_GadgetSupp p k.lay L o := by
    intro o ho
    have hn := hnames o ho
    cases o with
    | cnot c t' => exact ⟨hXZ _ hn.1, hXZ _ hn.2⟩
    | tof a b t' => exact ⟨hXZ _ hn.1, hXZ _ hn.2.1, hXZ _ hn.2.2⟩
    | child _ _ _ => trivial
    | cchild _ _ _ _ => trivial
    | kick q θ =>
      refine (sf_N2a_site p.W q (Kick.kConst (θ / 2) p.W 0) k.lay.cat.qubits k.lay.car.qubits).trans ?_
      intro y hy
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at hy
      simp only [Finset.mem_union]
      rcases hy with ((hy | hy) | hy) | hy
      · exact Or.inl (hy ▸ hXZ _ hn)
      · exact Or.inl (hcatL y hy)
      · exact Or.inr (mem_regQubitSet.mpr hy)
      · exact Or.inl (hy ▸ h0)
    | kreg Q s c =>
      refine (sf_N2a_reg Q s _ p.W (p.G Q.length s) k.lay.cat.qubits k.lay.car.qubits).trans ?_
      intro y hy
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at hy
      simp only [Finset.mem_union]
      rcases hy with ((hy | hy) | hy) | hy
      · refine Or.inl (Finset.mem_union_left _ (hAin y ?_))
        rcases hn.2 with h | h
        · exact Or.inl (h y hy)
        · exact Or.inr (h y hy)
      · exact Or.inl (hcatL y hy)
      · exact Or.inr (mem_regQubitSet.mpr hy)
      · exact Or.inl (hy ▸ h0)
  have hfwd := sf_opsLow_gadget_fwd P.negation p k.lay L _ hw hd hS
  have hpk := hfwd.2.2 (by
    obtain ⟨o, ho, hk'⟩ := hex
    exact ⟨o, ho, hk'⟩)
  unfold LowGate.peakQubitsFor lowerPhaseProductK
  rw [hpk, hLc, hcar, sf_width_interval]
  omega

end SF17
end Shor

namespace Shor
namespace AF

/-- `thm:pp`. -/
theorem pp_kick_peak : KickLower.PPKickPeakStmt := SF17.sf_N8

/-- `thm:pp2048`. -/
theorem pp_kick_peak2048 : KickCert.PPKick2048Stmt := SF17.sf_N11

end AF
end Shor
