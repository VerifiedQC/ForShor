import PhaseProduct.Physical.KMY

/-! Substitution at the physical child calls of a supplied KMY policy. The dirty
protocol calls its residue child on the intermediate ripple state. Each child
therefore supplies its diagonal action on arbitrary incoming physical bits. -/
namespace PhaseProduct.Physical.Policy

open Cuccaro KMY

variable {Q : Type} [DecidableEq Q]

/-- Fixed physical gates up to entry into the residue child. -/
def dirtyBefore (k : Option Q) (d : Q) (x z : Cells Q) (t : ℚ) : Circuit Q :=
  against k d z (-t) ++ up d x ++ against k (tip d x) z (t * radix x) ++ down d x ++
  product k [d] (dst x) (-t) ++ up d z ++ product k [tip d z] (dst x) (t * radix z) ++ down d z

/-- Uncomputation after the residue child exits, in reverse ripple order. -/
def dirtyAfter (d : Q) (x z : Cells Q) : Circuit Q :=
  inverse (down d z) ++ inverse (up d z) ++ inverse (down d x) ++ inverse (up d x)

/-- The residue product sits inside both add/unadd pairs. -/
def dirtyWith (k : Option Q) (d : Q) (x z : Cells Q) (t : ℚ)
    (residue : Circuit Q) : Circuit Q :=
  dirtyBefore k d x z t ++ (residue ++ dirtyAfter d x z)

/-- Two compensating phase terms preceding the dirty call in input reuse. -/
def reuseBefore (k : Option Q) (d e : Q) (x z : Cells Q) (t : ℚ) : Circuit Q :=
  against k d z (t * radix x) ++ against k e z (t * radix x)

/-- The input-reuse protocol calls the supplied compensated dirty helper. -/
def reuseWith (k : Option Q) (d e : Q) (x z : Cells Q) (t : ℚ)
    (dirtyBody : Circuit Q) : Circuit Q :=
  reuseBefore k d e x z t ++ dirtyBody

/-- Ordered zero, infinity and compensated sum calls of the split node. -/
def nodeWith (zero infinity one : Circuit Q) : Circuit Q := zero ++ (infinity ++ one)

private abbrev SameRun (p q : Circuit Q) := ∀ s, run p s = run q s

private theorem underPrefix (pre : Circuit Q) {p q : Circuit Q} (h : SameRun p q) :
    SameRun (pre ++ p) (pre ++ q) := by
  intro s
  simp only [run_append, h]

private theorem underSuffix (post : Circuit Q) {p q : Circuit Q} (h : SameRun p q) :
    SameRun (p ++ post) (q ++ post) := by
  intro s
  simp only [run_append, h]

theorem run_dirtyWith {k : Option Q} {d : Q} {x z : Cells Q} {t : ℚ}
    {residue : Circuit Q} (h : Legal k d x z)
    (hr : Diag residue (fun s => t * enableBit k s * value (dst x) s * value (dst z) s)) :
    Diag (dirtyWith k d x z t residue) (sumPhase k x z t) := by
  have eq : SameRun residue (product k (dst x) (dst z) t) :=
    fun s => (hr s).trans (run_product (paired_apart h).2 t s).symm
  have body : SameRun (dirtyWith k d x z t residue) (dirty k d x z t) := by
    have replacement := underPrefix (dirtyBefore k d x z t) (underSuffix (dirtyAfter d x z) eq)
    simpa only [dirtyWith, dirtyBefore, dirtyAfter, dirty, wrap, List.append_assoc] using replacement
  exact fun s => (body s).trans (run_dirty h t s)

theorem run_reuseWith {k : Option Q} {d e : Q} {x z : Cells Q} {t : ℚ}
    {dirtyBody : Circuit Q} (h : Legal k d x z)
    (he : e ∉ addr z) (hke : ∀ c ∈ k, c ≠ e) (hd : Diag dirtyBody (sumPhase k x z t)) :
    Diag (reuseWith k d e x z t dirtyBody) (sumPhase k (x ++ [(d,e)]) z t) := by
  have eq : SameRun dirtyBody (dirty k d x z t) :=
    fun s => (hd s).trans (run_dirty h t s).symm
  have body : SameRun (reuseWith k d e x z t dirtyBody) (reuse k d e x z t) :=
    by simpa only [reuseWith, reuseBefore, reuse, List.append_assoc] using
         underPrefix (reuseBefore k d e x z t) eq
  intro s
  rw [body s]
  simpa only [sumPhase, total, src, dst, List.map_append, List.map_cons, List.map_nil] using
    run_reuse h he hke t s

theorem run_nodeWith {k : Option Q} {x z : Cells Q} {t : ℚ}
    {zero infinity one : Circuit Q} (h0 : Apart k (src x) (src z)) (hlen : x.length = z.length)
    (hz : Diag zero (fun s => ((1-radix x)*t)*enableBit k s*value (src x) s*value (src z) s))
    (hi : Diag infinity (fun s => ((radix x^2-radix x)*t)*enableBit k s*value (dst x) s*value (dst z) s))
    (ho : Diag one (sumPhase k x z (radix x*t))) :
    Diag (nodeWith zero infinity one)
      (fun s => t*enableBit k s*value (src x ++ dst x) s*value (src z ++ dst z) s) := by
  have eq : SameRun zero (product k (src x) (src z) ((1-radix x)*t)) :=
    fun s => (hz s).trans (run_product h0 _ s).symm
  exact fun s => (underSuffix (infinity ++ one) eq s).trans (run_node h0 hlen hi ho s)

/-- Lift either signed or unsigned slot semantics to an arbitrary layout.
Only the named operand and control bits are inspected by the logical input. -/
theorem slot_exact {p : Circuit Q} (sl : Slot) (k : Option Q)
    (x : Fin sl.left.width → Q) (z : Fin sl.right.width → Q) (l : Layout Q)
    (hk : ∀ q ∈ k, l q = .control) (hx : ∀ i, l (x i) = .data) (hz : ∀ j, l (z j) = .data)
    (h : Diag p (fun s => spec sl ⟨s ∘ x, s ∘ z, k.elim true s⟩)) :
    Exact p l (fun v => spec sl ⟨logicalBits l v ∘ x, logicalBits l v ∘ z,
      k.elim true (logicalBits l v)⟩) := by
  intro s _
  rw [h s]
  have hleft : logicalBits l (toLogical l s) ∘ x = s ∘ x :=
    funext fun i => logicalBits_at l s (Or.inl (hx i))
  have hright : logicalBits l (toLogical l s) ∘ z = s ∘ z :=
    funext fun j => logicalBits_at l s (Or.inl (hz j))
  have hcontrol : k.elim true (logicalBits l (toLogical l s)) = k.elim true s := by
    cases k with
    | none => rfl
    | some c => exact logicalBits_at l s (Or.inr (hk c rfl))
  simp only [hleft, hright, hcontrol]

theorem unsigned_slot {p : Circuit Q} {k : Option Q} {x z : List Q} {t : ℚ}
    (h : Diag p (fun s => t*enableBit k s*value x s*value z s)) :
    Diag p (fun s => spec (unsignedSlot k x z t) (slotInput k x z t s)) := by
  intro s
  simpa only [slot_eq] using h s

theorem unsigned_diag {p : Circuit Q} {k : Option Q} {x z : List Q} {t : ℚ}
    (h : Diag p (fun s => spec (unsignedSlot k x z t) (slotInput k x z t s))) :
    Diag p (fun s => t*enableBit k s*value x s*value z s) := by
  intro s
  simpa only [slot_eq] using h s

/-- The same sum-phase projection applies to an external loan and to a
reused input bit. The helper's logical view specifies its full paired words. -/
theorem sum_exact {p : Circuit Q} {k : Option Q} {x z : Cells Q} {t : ℚ} (l : Layout Q)
    (hk : ∀ q ∈ k, l q = .control) (hx : ∀ q ∈ addr x, l q = .data)
    (hz : ∀ q ∈ addr z, l q = .data) (h : Diag p (sumPhase k x z t)) :
    Exact p l (fun v => sumPhase k x z t (logicalBits l v)) := by
  intro s _
  have ctrl : enableBit k (logicalBits l (toLogical l s)) = enableBit k s := by
    cases k with
    | none => rfl
    | some c =>
      change bitVal (logicalBits l (toLogical l s) c) = bitVal (s c)
      rw [logicalBits_at l s (Or.inr (hk c rfl))]
  have word (w : Cells Q) (hw : ∀ q ∈ addr w, l q = .data) :
      total w (logicalBits l (toLogical l s)) = total w s := by
    unfold total
    rw [value_agree (src w) _ s (fun q hq => logicalBits_at l s (Or.inl (hw q (src_addr w hq)))),
      value_agree (dst w) _ s (fun q hq => logicalBits_at l s (Or.inl (hw q (dst_addr w hq))))]
  rw [h s]
  simp only [sumPhase, ctrl, word x hx, word z hz]

end PhaseProduct.Physical.Policy
