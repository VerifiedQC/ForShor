import PhaseProduct.Physical.RationalLowering

namespace PhaseProduct.Physical.Compositional

variable {Q : Type} [DecidableEq Q] {e : Authority Q}

/-- An occurrence at its actual input and output, including its readiness. -/
structure Step (t : MixedTrace e) (s u : Bits Q) (a : ℚ) : Prop where
  ready : t.Ready s
  exactRun : run t.program s = (u,a)

theorem Step.seq {t v : MixedTrace e} {s u w : Bits Q} {a b : ℚ}
    (h : Step t s u a) (j : Step v u w b) : Step (MixedTrace.seq t v) s w (a+b) :=
  ⟨⟨h.ready, by simpa only [h.exactRun] using j.ready⟩,
   MixedTrace.seq_run t v s u w a b h.exactRun j.exactRun⟩

theorem Step.transport {t : MixedTrace e} {s u w : Bits Q} {a b : ℚ}
    (h : Step t s u a) (state : u = w) (angle : a = b) : Step t s w b := state ▸ angle ▸ h

/-- A local gate reads and writes only its declared physical addresses. -/
private theorem gate_local (g : Gate Q) {A : Set Q} {s u : Bits Q}
    (support : g.address ⊆ A) (same : ∀ q ∈ A, s q = u q) :
    g.angle s = g.angle u ∧ ∀ q ∈ A, g.step s q = g.step u q := by
  cases g with
  | phase t a =>
    have ht := same t (support (by simp [Gate.address]))
    exact ⟨by simp [Gate.angle,ht],same⟩
  | x t =>
    have ht := same t (support (by simp [Gate.address]))
    refine ⟨rfl, fun q hq => ?_⟩
    by_cases eq : q = t
    · subst q; simp_all [Gate.step]
    · simp [Gate.step,eq,ht,same q hq]
  | cx c t =>
    have hc := same c (support (by simp [Gate.address]))
    have ht := same t (support (by simp [Gate.address]))
    refine ⟨rfl, fun q hq => ?_⟩
    by_cases eq : q = t
    · subst q; simp_all [Gate.step]
    · simp [Gate.step,eq,ht,hc,same q hq]
  | ccx a b t =>
    have ha := same a (support (by simp [Gate.address]))
    have hb := same b (support (by simp [Gate.address]))
    have ht := same t (support (by simp [Gate.address]))
    refine ⟨rfl, fun q hq => ?_⟩
    by_cases eq : q = t
    · subst q; simp_all [Gate.step]
    · simp [Gate.step,eq,ht,ha,hb,same q hq]

theorem run_local {p : Circuit Q} {A : Set Q} {s u : Bits Q}
    (support : Supported p A) (same : ∀ q ∈ A, s q = u q) :
    (run p s).2 = (run p u).2 ∧ ∀ q ∈ A, (run p s).1 q = (run p u).1 q := by
  induction p generalizing s u with
  | nil => exact ⟨rfl,same⟩
  | cons g p ih =>
    have hg := gate_local g (support g (by simp)) same
    have ht := ih (fun a ha => support a (by simp [ha])) hg.2
    exact ⟨congrArg₂ (·+·) hg.1 ht.1, ht.2⟩

theorem localRun {p : Circuit Q} {A : Set Q} {s model u model' : Bits Q} {a : ℚ}
    (support : Supported p A) (before : ∀ q ∈ A, s q = model q)
    (h : run p model = (model',a)) (after : ∀ q ∈ A, u q = model' q)
    (outside : ∀ q ∉ A, u q = s q) : run p s = (u,a) := by
  have H := run_local support before
  rw [h] at H
  refine Prod.ext (funext fun q => ?_) H.1
  by_cases hq : q ∈ A
  · exact (H.2 q hq).trans (after q hq).symm
  · exact (run_frame support s hq).trans (outside q hq).symm

omit [DecidableEq Q] in
/-- The complete unsigned register encoding uniquely determines every bit,
including bits outside the logical child view. -/
theorem word_ext {s u : Bits Q} (qs : List Q)
    (value : ScaledAdd.value s qs = ScaledAdd.value u qs) :
    ∀ q ∈ qs, s q = u q := by
  induction qs with
  | nil => simp
  | cons t ts ih =>
    have tail : ScaledAdd.value s ts = ScaledAdd.value u ts := by
      cases a : s t <;> cases b : u t <;> simp [ScaledAdd.value,a,b] at value <;> omega
    have head : s t = u t := by
      cases a : s t <;> cases b : u t <;> simp_all [ScaledAdd.value]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact head
    · exact ih tail q hq

theorem finishWord {p : Circuit Q} {s u : Bits Q} (dst : List Q)
    (word : ScaledAdd.value (run p s).1 dst = ScaledAdd.value u dst)
    (frame : ∀ q, q ∉ dst → (run p s).1 q = s q)
    (unchanged : ∀ q, q ∉ dst → u q = s q)
    (zero : (run p s).2 = 0) : run p s = (u,0) := by
  refine Prod.ext (funext fun q => ?_) zero
  by_cases hq : q ∈ dst
  · exact word_ext dst word q hq
  · exact (frame q hq).trans (unchanged q hq).symm

def copyProgram (copies : List (Q × Q)) : Circuit Q := copies.map fun pair => .cx pair.1 pair.2

def paddedAdd (copies : List (Q × Q)) (c : Q) (ext dst : List Q)
    (terms : List ScaledAdd.Term) : Circuit Q :=
  copyProgram copies ++ ScaledAdd.program c ext dst terms ++ inverse (copyProgram copies)

/-- The conjugating circuit may alter the extended source or carry, but all
its addresses are disjoint from the destination. A modular core changes only
the destination, so its conjugator uncomputes even on the reached state. -/
theorem conjugate_add {prep core : Circuit Q} {c : Q} {ext dst : List Q} {a : ℤ}
    (s : Bits Q) (spec : ScaledAdd.Spec c ext dst a core) (valid : Valid prep)
    (separate : Supported prep {q | q ∉ dst}) (carry : (run prep s).1 c = false) :
    let out := run (prep ++ core ++ inverse prep) s
    out.2 = 0 ∧ (∀ q, q ∉ dst → out.1 q = s q) ∧
      ScaledAdd.value out.1 dst = (ScaledAdd.value s dst +
        a * ScaledAdd.value (run prep s).1 ext) % (2:ℤ)^dst.length := by
  let v := (run prep s).1
  let w := (run core v).1
  have back := run_inverse valid s
  have dis := (KMY.safe_inv ⟨valid,separate⟩).2
  have locality := run_local (s := w) (u := v) dis (fun q hq => spec.frame v q hq)
  change run (inverse prep) v = _ at back
  rw [back] at locality
  have before : ScaledAdd.value v dst = ScaledAdd.value s dst :=
    ScaledAdd.value_congr dst (fun q hq => run_frame separate s (by simpa using hq))
  have after : ScaledAdd.value (run (inverse prep) w).1 dst = ScaledAdd.value w dst :=
    ScaledAdd.value_congr dst (fun q hq => run_frame dis w (by simpa using hq))
  dsimp only
  rw [run_append,run_append]
  change (run prep s).2 + (run core v).2 + (run (inverse prep) w).2 = 0 ∧ _
  refine ⟨by rw [spec.zero,locality.1]; simp, locality.2, ?_⟩
  exact after.trans ((spec.modular v carry).trans (by rw [before]))

theorem paddedAdd_run (copies : List (Q × Q)) (c : Q) (ext dst : List Q)
    (terms : List ScaledAdd.Term) (s : Bits Q) (good : ScaledAdd.Good c ext dst)
    (valid : Valid (copyProgram copies))
    (separate : Supported (copyProgram copies) {q | q ∉ dst})
    (carry : (run (copyProgram copies) s).1 c = false) :
    let out := run (paddedAdd copies c ext dst terms) s
    out.2 = 0 ∧ (∀ q, q ∉ dst → out.1 q = s q) ∧
      ScaledAdd.value out.1 dst = (ScaledAdd.value s dst +
        PhaseProduct.ScaledAdd.coefficient terms *
          ScaledAdd.value (run (copyProgram copies) s).1 ext) % (2:ℤ)^dst.length :=
  conjugate_add s (ScaledAdd.program_spec c ext dst terms good) valid separate carry

/-- Release a prepared word region after establishing its complete prepared
state, including excess bits. -/
theorem release {prep : Circuit Q} {s u : Bits Q} (valid : Valid prep)
    (prepared : u = (run prep s).1) (zero : (run prep s).2 = 0) :
    run (inverse prep) u = (s,0) := by
  rw [prepared,run_inverse valid,zero,neg_zero]

#print axioms Step.seq
#print axioms localRun
#print axioms finishWord
#print axioms paddedAdd_run
#print axioms release

/-- Bitwise complement on an injective ordered word. -/
def complement (dst : List Q) : Circuit Q := dst.map Gate.x

theorem complement_run (dst : List Q) (s : Bits Q) (nodup : dst.Nodup) :
    let out := run (complement dst) s
    out.2 = 0 ∧ ∀ q, out.1 q = if q ∈ dst then !s q else s q := by
  induction dst generalizing s with
  | nil => simp [complement]
  | cons q dst ih =>
    obtain ⟨hq,hn⟩ := List.nodup_cons.mp nodup
    have H := ih ((Gate.x q).step s) hn
    change (0 + (run (complement dst) ((Gate.x q).step s)).2 = 0) ∧ _
    refine ⟨by simp [H.1],fun j => ?_⟩
    change (run (complement dst) ((Gate.x q).step s)).1 j = _
    rw [H.2]
    by_cases eq : j = q
    · subst j; simp [hq,Gate.step]
    · simp [eq,Gate.step]

omit [DecidableEq Q] in
theorem complemented_value {s u : Bits Q} (dst : List Q)
    (bits : ∀ q ∈ dst, u q = !s q) :
    ScaledAdd.value u dst = (2:ℤ)^dst.length - 1 - ScaledAdd.value s dst := by
  induction dst with
  | nil => simp [ScaledAdd.value]
  | cons q dst ih =>
    have tail := ih (fun j hj => bits j (by simp [hj]))
    have head := bits q (by simp)
    cases b : s q <;> simp [ScaledAdd.value,head,b,tail,pow_succ] <;> ring

def negateProgram (c first : Q) (padding dst : List Q) : Circuit Q :=
  complement dst ++ ([Gate.x first] ++ ScaledAdd.program c padding dst [⟨false,0⟩] ++
    inverse [Gate.x first])

/-- One's complement followed by addition of one, with every padding bit
and carry returned exactly. The caller proves the one-word at the reached entry. -/
theorem negate_run (c first : Q) (padding dst : List Q) (s : Bits Q)
    (good : ScaledAdd.Good c padding dst) (nodup : dst.Nodup) (apart : first ∉ dst)
    (carry : (run [Gate.x first] (run (complement dst) s).1).1 c = false)
    (one : ScaledAdd.value (run [Gate.x first] (run (complement dst) s).1).1 padding = 1) :
    let out := run (negateProgram c first padding dst) s
    out.2 = 0 ∧ (∀ q, q ∉ dst → out.1 q = s q) ∧
      ScaledAdd.value out.1 dst = (-ScaledAdd.value s dst) % (2:ℤ)^dst.length := by
  let v := (run (complement dst) s).1
  have hc := complement_run dst s nodup
  have hv : ScaledAdd.value v dst = (2:ℤ)^dst.length - 1 - ScaledAdd.value s dst :=
    complemented_value dst (fun q hq => by simpa [v,hq] using hc.2 q)
  have H := conjugate_add (prep := [Gate.x first]) v
    (ScaledAdd.program_spec c padding dst [⟨false,0⟩] good) (by simp [Valid,Gate.Valid])
    (by simpa [Supported,Gate.address] using apart) carry
  change _ ∧ _ ∧ _ at H
  dsimp only [negateProgram]
  rw [run_append]
  refine ⟨by simpa only [hc.1,zero_add] using H.1, fun q hq => ?_, ?_⟩
  · exact (H.2.1 q hq).trans (by simpa [v,hq] using hc.2 q)
  · rw [H.2.2,hv,one]
    change ((2:ℤ)^dst.length - 1 - ScaledAdd.value s dst + 1*1) % _ = _
    rw [show (2:ℤ)^dst.length - 1 - ScaledAdd.value s dst + 1*1 =
      -ScaledAdd.value s dst + (2:ℤ)^dst.length by ring, Int.add_emod_right]

#print axioms negate_run

/-- Preparation and sign extension may read a source repeatedly. Each target
is written once and the complete source bank is disjoint from all targets. -/
theorem copyProgram_run (copies : List (Q × Q)) (s : Bits Q)
    (unique : (copies.map Prod.snd).Nodup)
    (separate : ∀ p ∈ copies, p.1 ∉ copies.map Prod.snd) :
    let out := run (copyProgram copies) s
    out.2 = 0 ∧ (∀ p ∈ copies, out.1 p.2 = xor (s p.1) (s p.2)) ∧
      (∀ q, q ∉ copies.map Prod.snd → out.1 q = s q) := by
  induction copies generalizing s with
  | nil => simp [copyProgram]
  | cons pair rest ih =>
    obtain ⟨a,b⟩ := pair
    have hn := List.nodup_cons.mp unique
    let v := (Gate.cx a b).step s
    have stable (q : Q) (hq : q ≠ b) : v q = s q := by simp [v,Gate.step,hq]
    have tail := ih v hn.2 (fun p hp hq => separate p (by simp [hp]) (by simp [hq]))
    change 0 + (run (copyProgram rest) v).2 = 0 ∧ _
    refine ⟨by simp [tail.1],?_,?_⟩
    · intro p hp
      change (run (copyProgram rest) v).1 p.2 = _
      rcases List.mem_cons.mp hp with eq | hp
      · subst p
        exact (tail.2.2 b hn.1).trans (by simp [v,Gate.step])
      · have hs : p.1 ≠ b := by
          have h := separate p (by simp [hp])
          simpa using (fun heq : p.1 = b => h (by simp [heq]))
        have ht : p.2 ≠ b := by
          intro heq
          exact hn.1 (List.mem_map.mpr ⟨p,hp,heq⟩)
        simpa only [stable p.1 hs,stable p.2 ht] using tail.2.1 p hp
    · intro q hq
      change (run (copyProgram rest) v).1 q = _
      have hnq : q ≠ b ∧ q ∉ rest.map Prod.snd := by simpa using hq
      exact (tail.2.2 q hnq.2).trans (stable q hnq.1)

theorem prepare_bits (copies : List (Q × Q)) (s : Bits Q)
    (unique : (copies.map Prod.snd).Nodup)
    (separate : ∀ p ∈ copies, p.1 ∉ copies.map Prod.snd)
    (clean : ∀ q ∈ copies.map Prod.snd, s q = false) (p : Q × Q) (hp : p ∈ copies) :
    (run (copyProgram copies) s).1 p.2 = s p.1 := by
  simpa [clean p.2 (List.mem_map.mpr ⟨p,hp,rfl⟩)] using
    (copyProgram_run copies s unique separate).2.1 p hp

#print axioms prepare_bits

end PhaseProduct.Physical.Compositional
