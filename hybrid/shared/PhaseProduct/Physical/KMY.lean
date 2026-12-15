import ForShor.Shared.PhaseProduct.Physical.Adder
import PhaseProduct.Physical.Grid
import PhaseProduct.Physical.Borrow

namespace PhaseProduct.Physical.KMY

open PhaseProduct.Physical Cuccaro

variable {Q : Type} [DecidableEq Q]

abbrev src (p : Cells Q) := p.map Prod.fst
abbrev dst (p : Cells Q) := p.map Prod.snd

def value (w : List Q) (s : Bits Q) : ℚ := match w with
  | [] => 0
  | i :: l => bitVal (s i) + 2 * value l s

omit [DecidableEq Q] in
@[simp] theorem value_single (i : Q) (s : Bits Q) : value [i] s = bitVal (s i) := by simp [value]

omit [DecidableEq Q] in
theorem value_append (w v : List Q) (s : Bits Q) :
    value (w++v) s = value w s + (2:ℚ)^w.length * value v s := by
  induction w with
  | nil => simp [value]
  | cons i w ih => simp only [List.cons_append,List.length_cons,value,ih,pow_succ]; ring

omit [DecidableEq Q] in
theorem value_sum (w : List Q) (s : Bits Q) :
    value w s = ∑ i : Fin w.length, 2^i.val * bitVal (s (w.get i)) := by
  induction w with
  | nil => simp [value]
  | cons q qs ih =>
    refine Eq.trans ?_ (Fin.sum_univ_succ (fun i : Fin (qs.length+1) => (2:ℚ)^i.val * bitVal (s ((q::qs).get i)))).symm
    rw [value, ih, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, List.get_cons_zero,
      Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change 2 * ((2:ℚ)^i.val * bitVal (s (qs.get i))) = (2^i.val * 2) * bitVal (s (qs.get i))
    ring

omit [DecidableEq Q] in
theorem value_word (f : Q × Q → Q) (p : Cells Q) (s : Bits Q) :
    value (p.map f) s = word f s p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [value,word,bitVal,bit,ih]

omit [DecidableEq Q] in
theorem value_agree (w : List Q) (s u : Bits Q) (h : ∀ q ∈ w, s q = u q) :
    value w s = value w u := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [value,h i (by simp),ih (fun q hq => h q (by simp [hq]))]

def product (k : Option Q) (x z : List Q) (t : ℚ) : Circuit Q :=
  phaseGrid k x.get z.get (fun i j => t * 2^i.val * 2^j.val)

def Apart (k : Option Q) (x z : List Q) := (∀ a ∈ x, ∀ b ∈ z, a ≠ b) ∧
  (∀ c ∈ k, (∀ a ∈ x, c ≠ a) ∧ (∀ b ∈ z, c ≠ b))

omit [DecidableEq Q] in
private theorem to_gridApart {k : Option Q} {x z : List Q} (h : Apart k x z) :
    GridApart k x.get z.get := by
  exact ⟨fun i j => h.1 _ (List.get_mem ..) _ (List.get_mem ..),
    fun c hc => ⟨fun i => (h.2 c hc).1 _ (List.get_mem ..),
                 fun j => (h.2 c hc).2 _ (List.get_mem ..)⟩⟩

theorem run_product {k : Option Q} {x z : List Q} (h : Apart k x z) (t : ℚ) (s : Bits Q) :
    run (product k x z t) s = (s,t*enableBit k s*value x s*value z s) := by
  rw [product,run_phaseGrid (to_gridApart h),value_sum x,value_sum z]
  congr 1
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def Diag (p : Circuit Q) (f : Bits Q → ℚ) := ∀ s, run p s = (s,f s)

private theorem plus {p q : Circuit Q} {f g : Bits Q → ℚ} (hp : Diag p f) (hq : Diag q g) :
    Diag (p++q) (fun s => f s + g s) := by intro s; rw [run_append,hp,hq]

def wrap (p q : Circuit Q) : Circuit Q := p ++ (q ++ inverse p)

private theorem conjugate {p q : Circuit Q} {f : Bits Q → ℚ} (hp : Valid p) (hq : Diag q f) :
    Diag (wrap p q) (fun s => f (run p s).1) := by
  intro s
  rw [wrap,run_append,run_append,hq _,run_inverse hp]
  congr 1
  ring

def total (x : Cells Q) (s : Bits Q) := value (src x) s + value (dst x) s
def radix (x : Cells Q) : ℚ := 2^x.length

def against (k : Option Q) (d : Q) (z : Cells Q) (t : ℚ) : Circuit Q :=
  product k [d] (src z) t ++ product k [d] (dst z) t

def dirty (k : Option Q) (d : Q) (x z : Cells Q) (t : ℚ) : Circuit Q :=
  against k d z (-t) ++ wrap (up d x)
    (against k (tip d x) z (t*radix x) ++ wrap (down d x)
      (product k [d] (dst x) (-t) ++ wrap (up d z)
        (product k [tip d z] (dst x) (t*radix z) ++ wrap (down d z)
          (product k (dst x) (dst z) t))))

def reuse (k : Option Q) (d e : Q) (x z : Cells Q) (t : ℚ) : Circuit Q :=
  against k d z (t*radix x) ++ (against k e z (t*radix x) ++ dirty k d x z t)

def node (k : Option Q) (x z : Cells Q) (t : ℚ) (infinity one : Circuit Q) : Circuit Q :=
  product k (src x) (src z) ((1-radix x)*t) ++ (infinity ++ one)

/-- Geometry of both ripple views and of the persistent semantic control. -/
structure Legal (k : Option Q) (d : Q) (x z : Cells Q) : Prop where
  goodX : Good d x
  goodZ : Good d z
  xDirty : d ∉ addr x
  zDirty : d ∉ addr z
  apart : ∀ q ∈ addr x, q ∉ addr z
  controlDirty : ∀ q ∈ k, q ≠ d
  controlX : ∀ q ∈ k, q ∉ addr x
  controlZ : ∀ q ∈ k, q ∉ addr z

omit [DecidableEq Q] in
theorem src_addr (p : Cells Q) {q : Q} (hq : q ∈ src p) : q ∈ addr p := by
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp hq
  exact ⟨a,b,hm,Or.inl rfl⟩

omit [DecidableEq Q] in
theorem dst_addr (p : Cells Q) {q : Q} (hq : q ∈ dst p) : q ∈ addr p := by
  obtain ⟨⟨a,b⟩,hm,rfl⟩ := List.mem_map.mp hq
  exact ⟨a,b,hm,Or.inr rfl⟩

omit [DecidableEq Q] in
theorem tip_mem (d : Q) (p : Cells Q) : tip d p = d ∨ tip d p ∈ addr p := by
  induction p generalizing d with
  | nil => exact Or.inl rfl
  | cons k p ih =>
    rcases k with ⟨a,b⟩
    rcases ih a with h|h <;> simp [tip,h]

omit [DecidableEq Q] in
theorem apart_of_sets {k : Option Q} {u v : List Q} {A B : Set Q}
    (hu : ∀ q ∈ u, q ∈ A) (hv : ∀ q ∈ v, q ∈ B) (hab : ∀ q ∈ A, q ∉ B)
    (hka : ∀ q ∈ k, q ∉ A) (hkb : ∀ q ∈ k, q ∉ B) : Apart k u v := by
  exact ⟨fun a ha b hb e => hab a (hu a ha) (e ▸ hv b hb),
    fun c hc => ⟨fun a ha e => hka c hc (e ▸ hu a ha),
                 fun b hb e => hkb c hc (e ▸ hv b hb)⟩⟩

omit [DecidableEq Q] in
theorem bit_apart {k : Option Q} {a : Q} {z : Cells Q} {w : List Q}
    (h : a ∉ addr z) (hka : ∀ c ∈ k, c ≠ a) (hkz : ∀ c ∈ k, c ∉ addr z)
    (hw : ∀ q ∈ w, q ∈ addr z) : Apart k [a] w := by
  constructor
  · intro q hq b hb; simp only [List.mem_singleton] at hq; subst q
    exact fun e => h (e ▸ hw b hb)
  · intro c hc; exact ⟨by simpa using hka c hc, fun b hb e => hkz c hc (e ▸ hw b hb)⟩

theorem run_against {k : Option Q} {d : Q} {z : Cells Q}
    (h : d ∉ addr z) (hkd : ∀ c ∈ k, c ≠ d) (hkz : ∀ c ∈ k, c ∉ addr z) (t : ℚ) :
    Diag (against k d z t) (fun s => t*enableBit k s*bitVal (s d)*total z s) := by
  intro s
  rw [against,run_append,run_product (bit_apart h hkd hkz (fun _ hq => src_addr z hq)),
    run_product (bit_apart h hkd hkz (fun _ hq => dst_addr z hq))]
  simp only [value_single,total]
  congr 1
  ring

omit [DecidableEq Q] in
private theorem enable_congr {k : Option Q} {s v : Bits Q} (h : ∀ i ∈ k, s i = v i) :
    enableBit k s = enableBit k v := by cases k <;> simp [enableBit,h]

omit [DecidableEq Q] in
private theorem total_agree (p : Cells Q) {s v : Bits Q} (h : ∀ q ∈ addr p, s q = v q) :
    total p s = total p v := by
  rw [total,value_agree _ _ _ (fun q hq => h q (src_addr p hq)),
    value_agree _ _ _ (fun q hq => h q (dst_addr p hq))]
  rfl

private theorem up_outside (d : Q) (p : Cells Q) (s : Bits Q) {q : Q}
    (hd : q ≠ d) (h : q ∉ addr p) : (run (up d p) s).1 q = s q := by
  apply run_frame (supported d p (insert d (addr p)) (by simp) (by intro a ha; simp [ha])).1
  simp [hd,h]

private theorem full_outside {d : Q} {p : Cells Q} (good : Good d p) (s : Bits Q) {q : Q}
    (h : q ∉ addr p) : (run (down d p) (run (up d p) s).1).1 q = s q := by
  apply (ripple d p s good).1
  intro j hj e
  exact h (e ▸ ⟨j.1,j.2,hj,Or.inr rfl⟩)

theorem run_dirty {k : Option Q} {d : Q} {x z : Cells Q} (h : Legal k d x z)
    (t : ℚ) (s : Bits Q) :
    run (dirty k d x z t) s = (s,t*enableBit k s*total x s*total z s) := by
  let xu := (run (up d x) s).1
  let xs := (run (down d x) xu).1
  let zu := (run (up d z) xs).1
  let zs := (run (down d z) zu).1
  have zx (q : Q) (hz : q ∈ addr z) : q ∉ addr x := fun hx => h.apart q hx hz
  have ztip : tip d z ∉ addr x := by
    rcases tip_mem d z with e|e
    · simpa [e] using h.xDirty
    · exact zx _ e
  have xtip : tip d x ∉ addr z := by
    rcases tip_mem d x with e|e
    · simpa [e] using h.zDirty
    · exact h.apart _ e
  have kt (p : Cells Q) (hp : ∀ c ∈ k, c ∉ addr p) (q : Q) (hq : q ∈ k) : q ≠ tip d p := by
    intro e
    rcases tip_mem d p with hd|hm
    · exact h.controlDirty q hq (e.trans hd)
    · exact hp q hq (e ▸ hm)
  have ad := bit_apart h.xDirty h.controlDirty h.controlX (fun _ hq => dst_addr x hq)
  have av := bit_apart ztip (kt z h.controlZ) h.controlX (fun _ hq => dst_addr x hq)
  have axz := apart_of_sets (fun _ hq => dst_addr x hq) (fun _ hq => dst_addr z hq)
    h.apart h.controlX h.controlZ
  have proof := plus (run_against h.zDirty h.controlDirty h.controlZ (-t))
    (conjugate (valid d x h.goodX).1 (plus (run_against xtip (kt x h.controlX) h.controlZ (t*radix x))
      (conjugate (valid d x h.goodX).2 (plus (run_product ad (-t))
        (conjugate (valid d z h.goodZ).1 (plus (run_product av (t*radix z))
          (conjugate (valid d z h.goodZ).2 (run_product axz t))))))))
  have calcRun := proof s
  change run (dirty k d x z t) s = (s, -t * enableBit k s * bitVal (s d) * total z s +
    (t*radix x*enableBit k xu*bitVal (xu (tip d x))*total z xu +
    (-t*enableBit k xs*value [d] xs*value (dst x) xs +
    (t*radix z*enableBit k zu*value [tip d z] zu*value (dst x) zu +
    t*enableBit k zs*value (dst x) zs*value (dst z) zs)))) at calcRun
  have ux (q : Q) (hz : q ∈ addr z) : xu q = s q :=
    up_outside d x s (fun e => h.zDirty (e ▸ hz)) (zx q hz)
  have fx (q : Q) (hz : q ∈ addr z) : xs q = s q := full_outside h.goodX s (zx q hz)
  have uz (q : Q) (hx : q ∈ addr x) : zu q = xs q :=
    up_outside d z xs (fun e => h.xDirty (e ▸ hx)) (h.apart q hx)
  have fz (q : Q) (hx : q ∈ addr x) : zs q = xs q := full_outside h.goodZ xs (h.apart q hx)
  have exu : enableBit k xu = enableBit k s :=
    enable_congr (fun q hq => up_outside d x s (h.controlDirty q hq) (h.controlX q hq))
  have exs : enableBit k xs = enableBit k s :=
    enable_congr (fun q hq => full_outside h.goodX s (h.controlX q hq))
  have ezu : enableBit k zu = enableBit k xs :=
    enable_congr (fun q hq => up_outside d z xs (h.controlDirty q hq) (h.controlZ q hq))
  have ezs : enableBit k zs = enableBit k xs :=
    enable_congr (fun q hq => full_outside h.goodZ xs (h.controlZ q hq))
  have xd : xs d = s d := full_outside h.goodX s h.xDirty
  have ex := (ripple d x s h.goodX).2
  have ez := (ripple d z xs h.goodZ).2
  change word Prod.snd xs x + _ * bitVal (xu _) = _ at ex
  change word Prod.snd zs z + _ * bitVal (zu _) = _ at ez
  simp only [← value_word] at ex ez
  change value (dst x) xs + radix x * bitVal (xu (tip d x)) = total x s + bitVal (s d) at ex
  change value (dst z) zs + radix z * bitVal (zu (tip d z)) = total z xs + bitVal (xs d) at ez
  rw [total_agree z fx,xd] at ez
  rw [calcRun]
  simp only [value_single,exu,ezu,ezs,exs,total_agree z ux,xd,
    value_agree (dst x) zu xs (fun q hq => uz q (dst_addr x hq)),
    value_agree (dst x) zs xs (fun q hq => fz q (dst_addr x hq))]
  congr 1
  linear_combination t * enableBit k s * total z s * ex +
    t * enableBit k s * value (dst x) xs * ez

theorem run_reuse {k : Option Q} {d e : Q} {x z : Cells Q} (h : Legal k d x z)
    (he : e ∉ addr z) (hke : ∀ c ∈ k, c ≠ e) (t : ℚ) (s : Bits Q) :
    run (reuse k d e x z t) s =
      (s,t*enableBit k s*(value (src x ++ [d]) s + value (dst x ++ [e]) s)*total z s) := by
  rw [reuse,run_append,run_against h.zDirty h.controlDirty h.controlZ _ s,run_append,
    run_against he hke h.controlZ _ s,run_dirty h]
  simp only [value_append,value_single,
    src,dst,List.length_map,total,radix]
  congr 1
  ring

theorem run_node {k : Option Q} {x z : Cells Q} {t : ℚ} {infinity one : Circuit Q}
    (h0 : Apart k (src x) (src z)) (hlen : x.length = z.length)
    (hi : Diag infinity (fun s => (radix x^2-radix x)*t*enableBit k s*value (dst x) s*value (dst z) s))
    (ho : Diag one (fun s => radix x*t*enableBit k s*total x s*total z s)) (s : Bits Q) :
    run (node k x z t infinity one) s =
      (s,t*enableBit k s*value (src x ++ dst x) s*value (src z ++ dst z) s) := by
  rw [node,run_append,run_product h0,run_append,hi s,ho s]
  simp only [value_append,total,
    src,dst,List.length_map,radix,hlen]
  congr 1
  ring

def Safe (p : Circuit Q) (A : Set Q) := Valid p ∧ Supported p A

omit [DecidableEq Q] in
theorem safe_join {A : Set Q} {p q : Circuit Q} (hp : Safe p A) (hq : Safe q A) : Safe (p++q) A := by
  constructor <;> intro g hg <;> rcases List.mem_append.mp hg with hg|hg
  · exact hp.1 _ hg
  · exact hq.1 _ hg
  · exact hp.2 _ hg
  · exact hq.2 _ hg

omit [DecidableEq Q] in
theorem safe_inv {A : Set Q} {p : Circuit Q} (hp : Safe p A) : Safe (inverse p) A := by
  refine ⟨inverse_valid hp.1,?_⟩
  intro g hg
  simp only [inverse,List.mem_map,List.mem_reverse] at hg
  obtain ⟨u,hu,rfl⟩ := hg
  have H := hp.2 u hu
  cases u <;> exact H

omit [DecidableEq Q] in
theorem safe_wrap {A : Set Q} {p q : Circuit Q} (hp : Safe p A) (hq : Safe q A) : Safe (wrap p q) A :=
  safe_join hp (safe_join hq (safe_inv hp))

omit [DecidableEq Q] in
theorem safe_product {A : Set Q} {k : Option Q} {x z : List Q} (h : Apart k x z)
    (hk : ∀ c ∈ k, c ∈ A) (hx : ∀ q ∈ x, q ∈ A) (hz : ∀ q ∈ z, q ∈ A) (t : ℚ) :
    Safe (product k x z t) A :=
  ⟨phaseGrid_valid (to_gridApart h) _, phaseGrid_supported _ _ _ _ _ hk
    (fun _ => hx _ (List.get_mem ..)) (fun _ => hz _ (List.get_mem ..))⟩

omit [DecidableEq Q] in
theorem safe_against {k : Option Q} {d : Q} {z : Cells Q} {A : Set Q}
    (h : d ∉ addr z) (hkd : ∀ c ∈ k, c ≠ d) (hkz : ∀ c ∈ k, c ∉ addr z)
    (hk : ∀ c ∈ k, c ∈ A) (hd : d ∈ A) (hz : addr z ⊆ A) (t : ℚ) :
    Safe (against k d z t) A := by
  have held : ∀ q ∈ [d], q ∈ A := by simpa using hd
  exact safe_join (safe_product (bit_apart h hkd hkz (fun _ hq => src_addr z hq)) hk held
    (fun _ hq => hz (src_addr z hq)) t)
    (safe_product (bit_apart h hkd hkz (fun _ hq => dst_addr z hq)) hk held
      (fun _ hq => hz (dst_addr z hq)) t)

omit [DecidableEq Q] in
theorem safe_dirty {k : Option Q} {d : Q} {x z : Cells Q} {A : Set Q} (h : Legal k d x z)
    (hk : ∀ c ∈ k, c ∈ A) (hd : d ∈ A) (hx : addr x ⊆ A) (hz : addr z ⊆ A) (t : ℚ) :
    Safe (dirty k d x z t) A := by
  have tv (p : Cells Q) (hp : addr p ⊆ A) : tip d p ∈ A := by
    rcases tip_mem d p with e|e
    · simpa [e] using hd
    · exact hp e
  have td (p r : Cells Q) (hr : d ∉ addr r) (sep : ∀ q ∈ addr p, q ∉ addr r) :
      tip d p ∉ addr r := by
    rcases tip_mem d p with e|e
    · simpa [e] using hr
    · exact sep _ e
  have kt (p : Cells Q) (hp : ∀ c ∈ k, c ∉ addr p) (q : Q) (hq : q ∈ k) : q ≠ tip d p := by
    intro e
    rcases tip_mem d p with hd'|hm
    · exact h.controlDirty q hq (e.trans hd')
    · exact hp q hq (e ▸ hm)
  have ux : Safe (up d x) A := ⟨(valid d x h.goodX).1,(supported d x A hd hx).1⟩
  have dx : Safe (down d x) A := ⟨(valid d x h.goodX).2,(supported d x A hd hx).2⟩
  have uz : Safe (up d z) A := ⟨(valid d z h.goodZ).1,(supported d z A hd hz).1⟩
  have dz : Safe (down d z) A := ⟨(valid d z h.goodZ).2,(supported d z A hd hz).2⟩
  have ad := bit_apart h.xDirty h.controlDirty h.controlX (fun _ hq => dst_addr x hq)
  have ztip := td z x h.xDirty (fun q hq hxq => h.apart q hxq hq)
  have av := bit_apart ztip (kt z h.controlZ) h.controlX (fun _ hq => dst_addr x hq)
  have axz := apart_of_sets (fun _ hq => dst_addr x hq) (fun _ hq => dst_addr z hq)
    h.apart h.controlX h.controlZ
  have xd (q : Q) (hq : q ∈ dst x) := hx (dst_addr x hq)
  have zd (q : Q) (hq : q ∈ dst z) := hz (dst_addr z hq)
  exact safe_join (safe_against h.zDirty h.controlDirty h.controlZ hk hd hz (-t))
    (safe_wrap ux (safe_join (safe_against (td x z h.zDirty h.apart) (kt x h.controlX)
      h.controlZ hk (tv x hx) hz (t*radix x))
      (safe_wrap dx (safe_join (safe_product ad hk (by simpa using hd) xd (-t))
        (safe_wrap uz (safe_join (safe_product av hk (by simpa using tv z hz) xd (t*radix z))
          (safe_wrap dz (safe_product axz hk xd zd t))))))))

omit [DecidableEq Q] in
theorem safe_reuse {k : Option Q} {d e : Q} {x z : Cells Q} {A : Set Q} (h : Legal k d x z)
    (he : e ∉ addr z) (hke : ∀ c ∈ k, c ≠ e) (hk : ∀ c ∈ k, c ∈ A)
    (hd : d ∈ A) (heA : e ∈ A) (hx : addr x ⊆ A) (hz : addr z ⊆ A) (t : ℚ) :
    Safe (reuse k d e x z t) A :=
  safe_join (safe_against h.zDirty h.controlDirty h.controlZ hk hd hz _)
    (safe_join (safe_against he hke h.controlZ hk heA hz _) (safe_dirty h hk hd hx hz t))

omit [DecidableEq Q] in
theorem safe_node {k : Option Q} {x z : Cells Q} {t : ℚ} {infinity one : Circuit Q}
    {A : Set Q} (h0 : Apart k (src x) (src z)) (hk : ∀ c ∈ k, c ∈ A)
    (hx : addr x ⊆ A) (hz : addr z ⊆ A) (hi : Safe infinity A) (ho : Safe one A) :
    Safe (node k x z t infinity one) A :=
  safe_join (safe_product h0 hk (fun _ hq => hx (src_addr x hq)) (fun _ hq => hz (src_addr z hq)) _)
    (safe_join hi ho)

/-- Fully instantiated two-way providers. Only node itself exposes the replacement hooks. -/
def externalNode (k : Option Q) (d : Q) (x z : Cells Q) (t : ℚ) : Circuit Q :=
  node k x z t (product k (dst x) (dst z) ((radix x^2-radix x)*t))
    (dirty k d x z (radix x*t))

def internalNode (k : Option Q) (d e : Q) (x z : Cells Q) (t : ℚ) : Circuit Q :=
  let full := x ++ [(d,e)]
  node k full z t (product k (dst full) (dst z) ((radix full^2-radix full)*t))
    (reuse k d e x z (radix full*t))

omit [DecidableEq Q] in
theorem paired_apart {k : Option Q} {d : Q} {x z : Cells Q} (h : Legal k d x z) :
    Apart k (src x) (src z) ∧ Apart k (dst x) (dst z) :=
  ⟨apart_of_sets (fun _ hq => src_addr x hq) (fun _ hq => src_addr z hq)
    h.apart h.controlX h.controlZ,
   apart_of_sets (fun _ hq => dst_addr x hq) (fun _ hq => dst_addr z hq)
    h.apart h.controlX h.controlZ⟩

theorem run_externalNode {k : Option Q} {d : Q} {x z : Cells Q}
    (h : Legal k d x z) (hle : x.length = z.length) (t : ℚ) (s : Bits Q) :
    run (externalNode k d x z t) s =
      (s,t*enableBit k s*value (src x ++ dst x) s*value (src z ++ dst z) s) :=
  run_node (paired_apart h).1 hle (run_product (paired_apart h).2 _) (run_dirty h _) s

omit [DecidableEq Q] in
theorem safe_externalNode {k : Option Q} {d : Q} {x z : Cells Q} {A : Set Q}
    (h : Legal k d x z) (hk : ∀ c ∈ k, c ∈ A) (hd : d ∈ A)
    (hx : addr x ⊆ A) (hz : addr z ⊆ A) (t : ℚ) : Safe (externalNode k d x z t) A :=
  safe_node (paired_apart h).1 hk hx hz
    (safe_product (paired_apart h).2 hk (fun _ hq => hx (dst_addr x hq))
      (fun _ hq => hz (dst_addr z hq)) _) (safe_dirty h hk hd hx hz _)

structure ReuseLegal (k : Option Q) (d e : Q) (x z : Cells Q) : Prop extends Legal k d x z where
  highFresh : e ∉ addr x
  highDirty : e ≠ d
  highZ : e ∉ addr z
  controlHigh : ∀ c ∈ k, c ≠ e

theorem addr_snoc {q d e : Q} {x : Cells Q} :
    q ∈ addr (x ++ [(d,e)]) ↔ q ∈ addr x ∨ q = d ∨ q = e := by
  induction x with
  | nil => simp
  | cons p x ih =>
    rcases p with ⟨a,b⟩
    simp only [List.cons_append,mem_addr_cons,ih]
    tauto

theorem full_apart {k : Option Q} {d e : Q} {x z : Cells Q} (h : ReuseLegal k d e x z) :
    Apart k (src (x++[(d,e)])) (src z) ∧ Apart k (dst (x++[(d,e)])) (dst z) := by
  have hz (q : Q) (hq : q ∈ addr (x++[(d,e)])) : q ∉ addr z := by
    rcases addr_snoc.mp hq with hx | rfl | rfl
    · exact h.apart q hx
    · exact h.zDirty
    · exact h.highZ
  have hc (q : Q) (hq : q ∈ k) : q ∉ addr (x++[(d,e)]) := by
    rw [addr_snoc]
    exact fun hm => hm.elim (h.controlX q hq) (fun hm => hm.elim (h.controlDirty q hq) (h.controlHigh q hq))
  exact ⟨apart_of_sets (fun _ hm => src_addr _ hm) (fun _ hm => src_addr _ hm) hz hc h.controlZ,
    apart_of_sets (fun _ hm => dst_addr _ hm) (fun _ hm => dst_addr _ hm) hz hc h.controlZ⟩

theorem run_internalNode {k : Option Q} {d e : Q} {x z : Cells Q} (h : ReuseLegal k d e x z)
    (hle : (x++[(d,e)]).length = z.length) (t : ℚ) (s : Bits Q) :
    let full := x++[(d,e)]
    run (internalNode k d e x z t) s =
      (s,t*enableBit k s*value (src full ++ dst full) s*value (src z ++ dst z) s) := by
  apply run_node (full_apart h).1 hle (run_product (full_apart h).2 _)
  intro v
  simpa [total,src,dst] using run_reuse h.toLegal h.highZ h.controlHigh (radix (x++[(d,e)])*t) v

theorem safe_internalNode {k : Option Q} {d e : Q} {x z : Cells Q} {A : Set Q}
    (h : ReuseLegal k d e x z) (hk : ∀ c ∈ k, c ∈ A)
    (hx : addr (x++[(d,e)]) ⊆ A) (hz : addr z ⊆ A) (t : ℚ) :
    Safe (internalNode k d e x z t) A := by
  have hd : d ∈ A := hx (addr_snoc.mpr (Or.inr (Or.inl rfl)))
  have he : e ∈ A := hx (addr_snoc.mpr (Or.inr (Or.inr rfl)))
  have hl : addr x ⊆ A := fun _ hq => hx (addr_snoc.mpr (Or.inl hq))
  exact safe_node (full_apart h).1 hk hx hz
    (safe_product (full_apart h).2 hk (fun _ hq => hx (dst_addr _ hq)) (fun _ hq => hz (dst_addr _ hq)) _)
    (safe_reuse h.toLegal h.highZ h.controlHigh hk hd he hl hz _)

/-- Boolean writes exclude phase targets, as specified by the borrow authority. -/
def WritesWithin (p : Circuit Q) (A : Set Q) := ∀ g ∈ p, g.writes ⊆ A

omit [DecidableEq Q] in
theorem writes_of_support {A : Set Q} {p : Circuit Q} (h : Supported p A) : WritesWithin p A := by
  intro g hg q hq
  apply h g hg
  cases g <;> simp_all [Gate.writes,Gate.address]

omit [DecidableEq Q] in
theorem writes_product (k : Option Q) (x z : List Q) (t : ℚ) (A : Set Q)
    (hx : ∀ q ∈ x, q ∈ A) (hz : ∀ q ∈ z, q ∈ A) : WritesWithin (product k x z t) A := by
  apply sequence_all
  intro i
  apply sequence_all
  intro j g hg
  have hi := hx (x.get i) (List.get_mem ..)
  have hj := hz (z.get j) (List.get_mem ..)
  change x[i.val] ∈ A at hi
  change z[j.val] ∈ A at hj
  cases k <;> simp [cell,triplePhase,controlledPhase] at hg <;>
    rcases hg with h|hg <;> repeat' first | subst g; simp [Gate.writes,hi,hj] | rcases hg with h|hg

omit [DecidableEq Q] in
theorem writes_join {p q : Circuit Q} {A : Set Q} (hp : WritesWithin p A) (hq : WritesWithin q A) :
    WritesWithin (p++q) A := fun g hg => (List.mem_append.mp hg).elim (hp g) (hq g)

omit [DecidableEq Q] in
theorem writes_wrap {p q : Circuit Q} {A : Set Q} (hp : WritesWithin p A) (hq : WritesWithin q A) :
    WritesWithin (wrap p q) A := by
  refine writes_join hp (writes_join hq ?_)
  intro g hg
  simp only [inverse,List.mem_map,List.mem_reverse] at hg
  obtain ⟨u,hu,rfl⟩ := hg
  have H := hp u hu
  cases u <;> exact H

omit [DecidableEq Q] in
theorem writes_against (k : Option Q) (d : Q) (z : Cells Q) (t : ℚ) {A : Set Q}
    (hd : d ∈ A) (hz : addr z ⊆ A) : WritesWithin (against k d z t) A :=
  writes_join (writes_product k _ _ t A (by simpa using hd) (fun _ hq => hz (src_addr z hq)))
    (writes_product k _ _ t A (by simpa using hd) (fun _ hq => hz (dst_addr z hq)))

omit [DecidableEq Q] in
theorem writes_dirty (k : Option Q) (d : Q) (x z : Cells Q) (t : ℚ) {A : Set Q}
    (hd : d ∈ A) (hx : addr x ⊆ A) (hz : addr z ⊆ A) : WritesWithin (dirty k d x z t) A := by
  have tv (p : Cells Q) (hp : addr p ⊆ A) : tip d p ∈ A := by
    rcases tip_mem d p with e|e
    · simpa [e] using hd
    · exact hp e
  have xd (q : Q) (hq : q ∈ dst x) := hx (dst_addr x hq)
  have zd (q : Q) (hq : q ∈ dst z) := hz (dst_addr z hq)
  obtain ⟨ux,dx⟩ := supported d x A hd hx
  obtain ⟨uz,dz⟩ := supported d z A hd hz
  exact writes_join (writes_against k d z _ hd hz)
    (writes_wrap (writes_of_support ux) (writes_join (writes_against k _ z _ (tv x hx) hz)
      (writes_wrap (writes_of_support dx) (writes_join (writes_product k _ _ _ A (by simpa using hd) xd)
        (writes_wrap (writes_of_support uz) (writes_join (writes_product k _ _ _ A (by simpa using tv z hz) xd)
          (writes_wrap (writes_of_support dz) (writes_product k _ _ _ A xd zd))))))))

omit [DecidableEq Q] in
theorem writes_reuse (k : Option Q) (d e : Q) (x z : Cells Q) (t : ℚ) {A : Set Q}
    (hd : d ∈ A) (he : e ∈ A) (hx : addr x ⊆ A) (hz : addr z ⊆ A) :
    WritesWithin (reuse k d e x z t) A :=
  writes_join (writes_against _ _ _ _ hd hz)
    (writes_join (writes_against _ _ _ _ he hz) (writes_dirty _ _ _ _ _ hd hx hz))

omit [DecidableEq Q] in
theorem writes_node (k : Option Q) (x z : Cells Q) (t : ℚ) {i o : Circuit Q} {A : Set Q}
    (hx : addr x ⊆ A) (hz : addr z ⊆ A) (hi : WritesWithin i A) (ho : WritesWithin o A) :
    WritesWithin (node k x z t i o) A :=
  writes_join (writes_product _ _ _ _ A (fun _ hq => hx (src_addr x hq))
    (fun _ hq => hz (src_addr z hq))) (writes_join hi ho)

omit [DecidableEq Q] in
theorem writes_externalNode (k : Option Q) (d : Q) (x z : Cells Q) (t : ℚ) {A : Set Q}
    (hd : d ∈ A) (hx : addr x ⊆ A) (hz : addr z ⊆ A) :
    WritesWithin (externalNode k d x z t) A :=
  writes_node k x z t hx hz (writes_product k _ _ _ A (fun _ hq => hx (dst_addr x hq))
    (fun _ hq => hz (dst_addr z hq))) (writes_dirty k d x z _ hd hx hz)

theorem writes_internalNode (k : Option Q) (d e : Q) (x z : Cells Q) (t : ℚ) {A : Set Q}
    (hx : addr (x++[(d,e)]) ⊆ A) (hz : addr z ⊆ A) : WritesWithin (internalNode k d e x z t) A :=
  writes_node k _ z t hx hz (writes_product k _ _ _ A (fun _ hq => hx (dst_addr _ hq))
    (fun _ hq => hz (dst_addr z hq)))
    (writes_reuse k d e x z _ (hx (addr_snoc.mpr (Or.inr (Or.inl rfl))))
      (hx (addr_snoc.mpr (Or.inr (Or.inr rfl)))) (fun _ hq => hx (addr_snoc.mpr (Or.inl hq))) hz)

omit [DecidableEq Q] in
theorem permitted_of_bounds {p : Circuit Q} {e : Authority Q} {W : Set Q}
    (h : Safe p e.access) (hw : WritesWithin p W) (hc : ∀ q ∈ W, q ∉ e.controls) :
    ∀ g ∈ p, Permitted e g := fun g hg =>
  ⟨h.1 g hg,h.2 g hg,fun q hq => hc q (hw g hg hq)⟩

/-- Evaluate a phase formula on the logical coordinates of an authorized layout. -/
def logicalBits (l : Layout Q) (v : Logical l) : Bits Q := fun q =>
  if h : l q = .data ∨ l q = .control then v ⟨q,h⟩ else false

omit [DecidableEq Q] in
theorem logicalBits_at (l : Layout Q) (s : Bits Q) {q : Q} (h : l q = .data ∨ l q = .control) :
    logicalBits l (toLogical l s) q = s q := by simp [logicalBits,toLogical,h]

def sumPhase (k : Option Q) (x z : Cells Q) (t : ℚ) (s : Bits Q) :=
  t*enableBit k s*total x s*total z s

theorem dirty_exact {k : Option Q} {d : Q} {x z : Cells Q} (h : Legal k d x z) (l : Layout Q)
    (hk : ∀ q ∈ k, l q = .control) (hx : ∀ q ∈ addr x, l q = .data)
    (hz : ∀ q ∈ addr z, l q = .data) (t : ℚ) :
    Exact (dirty k d x z t) l (fun v => sumPhase k x z t (logicalBits l v)) := by
  intro s _
  rw [run_dirty h]
  have hc := enable_congr (k:=k) (fun q hq => logicalBits_at l s (Or.inr (hk q hq)))
  have xx := total_agree x (fun q hq => logicalBits_at l s (Or.inl (hx q hq)))
  have zz := total_agree z (fun q hq => logicalBits_at l s (Or.inl (hz q hq)))
  simp only [sumPhase,hc,xx,zz]

theorem dirty_reference {R : Type} {k : Option Q} {d : Q} {x z : Cells Q}
    (h : Legal k d x z) (l : Layout Q) (hd : l d = .dirty)
    (hk : ∀ q ∈ k, l q = .control) (hx : ∀ q ∈ addr x, l q = .data)
    (hz : ∀ q ∈ addr z, l q = .data) (t : ℚ) (ψ : Payload l × R → ℂ) :
    let A := {q | l q ≠ .frame}
    let safe := safe_dirty (A:=A) h
      (by intro q hq; simp [A,hk q hq]) (by simp [A,hd])
      (by intro q hq; simp [A,hx q hq]) (by intro q hq; simp [A,hz q hq]) t
    evolve (dirty k d x z t) safe.1 (embed l ψ) =
      embed l (ideal l (fun v => sumPhase k x z t (logicalBits l v)) ψ) := by
  apply exact_reference
  exact dirty_exact h l hk hx hz t

/-- Logical register shape and control flag for the same named, unsigned physical words. -/
def unsignedSlot (k : Option Q) (x z : List Q) (t : ℚ) : Slot :=
  ⟨⟨x.length,false⟩, ⟨z.length,false⟩, t, k.isSome⟩

def slotInput (k : Option Q) (x z : List Q) (t : ℚ) (s : Bits Q) :
    Input (unsignedSlot k x z t) :=
  ⟨fun i => s (x.get i), fun j => s (z.get j), k.elim true s⟩

omit [DecidableEq Q] in
theorem value_decode (w : List Q) (s : Bits Q) :
    value w s = (decode ⟨w.length,false⟩ (fun i => s (w.get i)) : ℚ) := by
  rw [value_sum]
  simp only [decode,weight,Bool.false_and,Bool.false_eq_true,ite_false]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases s (w.get i) <;> simp [bitVal,digit]

omit [DecidableEq Q] in
theorem enable_enabled (k : Option Q) (x z : List Q) (t : ℚ) (s : Bits Q) :
    enableBit k s = enabled (unsignedSlot k x z t) (slotInput k x z t s) := by
  cases k with
  | none => simp [enableBit,enabled,unsignedSlot,slotInput]
  | some c => cases hs : s c <;> simp [enableBit,enabled,unsignedSlot,slotInput,bitVal,hs]

omit [DecidableEq Q] in
theorem slot_eq (k : Option Q) (x z : List Q) (t : ℚ) (s : Bits Q) :
    t * enableBit k s * value x s * value z s =
      spec (unsignedSlot k x z t) (slotInput k x z t s) := by
  rw [spec,← enable_enabled,value_decode,value_decode]
  simp only [unsignedSlot,slotInput]
  rw [mul_comm t (enableBit k s)]

theorem product_slot {k : Option Q} {x z : List Q} (h : Apart k x z) (t : ℚ) (s : Bits Q) :
    run (product k x z t) s = (s,spec (unsignedSlot k x z t) (slotInput k x z t s)) := by
  rw [run_product h,slot_eq]

theorem externalNode_slot {k : Option Q} {d : Q} {x z : Cells Q}
    (h : Legal k d x z) (hlen : x.length = z.length) (t : ℚ) (s : Bits Q) :
    let xs := src x ++ dst x
    let zs := src z ++ dst z
    run (externalNode k d x z t) s = (s,spec (unsignedSlot k xs zs t) (slotInput k xs zs t s)) := by
  rw [run_externalNode h hlen,slot_eq]

theorem internalNode_slot {k : Option Q} {d e : Q} {x z : Cells Q}
    (h : ReuseLegal k d e x z) (hlen : (x++[(d,e)]).length = z.length) (t : ℚ) (s : Bits Q) :
    let full := x++[(d,e)]
    let xs := src full ++ dst full
    let zs := src z ++ dst z
    run (internalNode k d e x z t) s = (s,spec (unsignedSlot k xs zs t) (slotInput k xs zs t s)) := by
  rw [run_internalNode h hlen,slot_eq]

/-- Lift an unsigned basis-slot realization to the logical code for an arbitrary
physical layout. The physical bits outside the specified data/control coordinates
may have any value allowed on the code. -/
theorem slot_exact {p : Circuit Q} {k : Option Q} {x z : List Q} {t : ℚ} (l : Layout Q)
    (hk : ∀ q ∈ k, l q = .control) (hx : ∀ q ∈ x, l q = .data) (hz : ∀ q ∈ z, l q = .data)
    (h : ∀ s, run p s = (s, spec (unsignedSlot k x z t) (slotInput k x z t s))) :
    Exact p l (fun v => spec (unsignedSlot k x z t) (slotInput k x z t (logicalBits l v))) := by
  intro s _
  change run p s = (s, spec (unsignedSlot k x z t) (slotInput k x z t (logicalBits l (toLogical l s))))
  rw [h, ← slot_eq, ← slot_eq]
  have hc := enable_congr (k:=k) (fun q hq => logicalBits_at l s (Or.inr (hk q hq)))
  have xx := value_agree x (logicalBits l (toLogical l s)) s (fun q hq => logicalBits_at l s (Or.inl (hx q hq)))
  have zz := value_agree z (logicalBits l (toLogical l s)) s (fun q hq => logicalBits_at l s (Or.inl (hz q hq)))
  rw [hc,xx,zz]

end PhaseProduct.Physical.KMY
