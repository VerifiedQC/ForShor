import ForShor.ShorVerification.ElemGate.DesignParameters.Proofs.Adder

/-!
# The multi-controlled `X` flips its target

`bit_mcx`: `mcx xs hs t` flips `t` by the AND of the controls `xs` and changes no other qubit, whatever the state of
the helpers `hs`. `bit_toffoliLadder` says a Toffoli ladder flips each node by `ladderFlip`, the AND of the bottom
control and the controls up to that node; the multi-controlled `X` runs two ladders, the second without the top node,
so every flip but the top one cancels.
-/

namespace Shor

open RegEncoding ElemGate

variable {Basis : Type*} [RegEncoding Basis]

/-- The AND of the bits of `l`. -/
def andBits (l : List ℕ) (b : Basis) : Bool := l.all fun q => bit q b

/-- The bit by which `toffoliLadder x cs ns` flips the qubit `q`. -/
def ladderFlip (x : ℕ) : List ℕ → List ℕ → Basis → ℕ → Bool
  | c :: cs, n :: ns, b, q => if q = n then (bit x b && andBits (c :: cs) b) else ladderFlip x cs ns b q
  | _, _, _, _ => false

theorem andBits_nil (b : Basis) : andBits [] b = true := rfl

theorem andBits_cons (q : ℕ) (l : List ℕ) (b : Basis) : andBits (q :: l) b = (bit q b && andBits l b) := rfl

theorem andBits_congr : ∀ (l : List ℕ) {b b' : Basis}, (∀ q ∈ l, bit q b = bit q b') → andBits l b = andBits l b'
  | [], _, _, _ => rfl
  | q :: l, b, b', h => by
    rw [andBits_cons, andBits_cons, h q (by simp), andBits_congr l fun p hp => h p (by simp [hp])]

theorem ladderFlip_head (x c n : ℕ) (cs ns : List ℕ) (b : Basis) :
    ladderFlip x (c :: cs) (n :: ns) b n = (bit x b && andBits (c :: cs) b) := by
  simp [ladderFlip]

theorem ladderFlip_cons_of_ne {x c n q : ℕ} {cs ns : List ℕ} {b : Basis} (hq : q ≠ n) :
    ladderFlip x (c :: cs) (n :: ns) b q = ladderFlip x cs ns b q := by
  simp [ladderFlip, hq]

theorem ladderFlip_of_not_mem (x : ℕ) : ∀ (cs ns : List ℕ) (b : Basis) (q : ℕ), q ∉ ns →
    ladderFlip x cs ns b q = false
  | c :: cs, n :: ns, b, q, hq => by
    rw [ladderFlip_cons_of_ne fun h => hq (by simp [h])]
    exact ladderFlip_of_not_mem x cs ns b q fun h => hq (by simp [h])
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl

theorem ladderFlip_congr (x : ℕ) : ∀ (cs ns : List ℕ) {b b' : Basis} (q : ℕ), bit x b = bit x b' →
    (∀ c ∈ cs, bit c b = bit c b') → ladderFlip x cs ns b q = ladderFlip x cs ns b' q
  | c :: cs, n :: ns, b, b', q, hx, hc => by
    simp only [ladderFlip]
    rw [hx, andBits_congr (c :: cs) hc, ladderFlip_congr x cs ns q hx fun p hp => hc p (by simp [hp])]
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl

/-- A Toffoli ladder flips each node by `ladderFlip` and changes no other qubit. -/
theorem bit_toffoliLadder (x : ℕ) : ∀ (cs ns : List ℕ), cs.length = ns.length → ns.Nodup → x ∉ cs → x ∉ ns →
    (∀ q ∈ cs, q ∉ ns) → ∀ (b : Basis) (q : ℕ),
    bit q (basisMap (toffoliLadder x cs ns) b) = xor (bit q b) (ladderFlip x cs ns b q)
  | [], [], _, _, _, _, _, b, q => by simp [toffoliLadder, basisMap, ladderFlip]
  | [c], [n], _, _, hxc, hxn, hcn, b, q => by
    have hxc' : x ≠ c := fun h => hxc (by simp [h])
    have hxn' : x ≠ n := fun h => hxn (by simp [h])
    have hcn' : c ≠ n := fun h => hcn c (by simp) (by simp [h])
    show bit q (toffoliBasis x c n b) = _
    rw [bit_toffoliBasis x c n hxc' hxn' hcn' b q]
    by_cases hq : q = n
    · subst hq; simp [ladderFlip, andBits]
    · simp [ladderFlip, hq]
  | c :: c' :: cs, n :: n' :: ns, hlen, hnd, hxc, hxn, hcs, b, q => by
    have hn : n ∉ n' :: ns := (List.nodup_cons.1 hnd).1
    have hnn' : n' ≠ n := fun h => hn (by simp [h])
    have hc : c ∉ n :: n' :: ns := hcs c (by simp)
    have hcn₁ : c ≠ n := fun h => hc (by simp [h])
    have hcn₂ : c ≠ n' := fun h => hc (by simp [h])
    have hc_tail : c ∉ n' :: ns := fun h => hc (List.mem_cons_of_mem _ h)
    have hxn₁ : x ≠ n := fun h => hxn (by simp [h])
    have hx_tail : x ∉ n' :: ns := fun h => hxn (List.mem_cons_of_mem _ h)
    have hx_ctail : x ∉ c' :: cs := fun h => hxc (List.mem_cons_of_mem _ h)
    have hcs_tail : ∀ p ∈ c' :: cs, p ∉ n' :: ns := fun p hp h =>
      hcs p (List.mem_cons_of_mem _ hp) (List.mem_cons_of_mem _ h)
    have hn_ctail : ∀ p ∈ c' :: cs, p ≠ n := fun p hp h =>
      hcs p (List.mem_cons_of_mem _ hp) (by simp [h])
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Basis, b₁ = toffoliBasis c n' n b := ⟨_, rfl⟩
    have h₁ : ∀ p, bit p b₁ = if p = n then xor (bit n b) (bit c b && bit n' b) else bit p b := fun p => by
      rw [hb₁, bit_toffoliBasis c n' n hcn₂ hcn₁ hnn']
    have ih := bit_toffoliLadder x (c' :: cs) (n' :: ns) (by simpa using hlen) hnd.of_cons hx_ctail hx_tail
      hcs_tail b₁
    have hB₂ : ∀ p, bit p (basisMap (toffoliLadder x (c' :: cs) (n' :: ns)) b₁) =
        xor (bit p b₁) (ladderFlip x (c' :: cs) (n' :: ns) b p) := fun p => by
      rw [ih, ladderFlip_congr x _ _ (b := b₁) (b' := b) p (by rw [h₁ x, ite_eq_right hxn₁])
        fun d hd => by rw [h₁ d, ite_eq_right (hn_ctail d hd)]]
    have hmap : basisMap (toffoliLadder x (c :: c' :: cs) (n :: n' :: ns)) b =
        toffoliBasis c n' n (basisMap (toffoliLadder x (c' :: cs) (n' :: ns)) b₁) := by rw [hb₁]; rfl
    rw [hmap, bit_toffoliBasis c n' n hcn₂ hcn₁ hnn']
    by_cases hq : q = n
    · rw [hq, ite_eq_left rfl, hB₂, hB₂, hB₂, ladderFlip_of_not_mem x _ _ b n hn,
        ladderFlip_of_not_mem x _ _ b c hc_tail, ladderFlip_head, ladderFlip_head, h₁ n, h₁ c, h₁ n',
        ite_eq_left rfl, ite_eq_right hcn₁, ite_eq_right hnn', andBits_cons c (c' :: cs) b]
      cases bit n b <;> cases bit c b <;> cases bit n' b <;> cases bit x b <;> cases andBits (c' :: cs) b <;> rfl
    · rw [ite_eq_right hq, hB₂, h₁ q, ite_eq_right hq, ladderFlip_cons_of_ne hq]
  | [], _ :: _, hlen, _, _, _, _, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _, _, _, _, _ => absurd hlen (by simp)
  | [_], _ :: _ :: _, hlen, _, _, _, _, _, _ => absurd hlen (by simp)
  | _ :: _ :: _, [_], hlen, _, _, _, _, _, _ => absurd hlen (by simp)

/-- The multi-controlled `X` flips its target by the AND of its controls and changes no other qubit, whatever the
state of its helpers. -/
theorem bit_mcx (xs hs : List ℕ) (t : ℕ) (hxs : xs.Nodup) (htx : t ∉ xs) (hhs : hs.Nodup) (hth : t ∉ hs)
    (hxh : ∀ q ∈ xs, q ∉ hs) (hk : xs.length ≤ hs.length + 2) (b : Basis) (q : ℕ) :
    bit q (basisMap (mcx xs hs t) b) = if q = t then xor (bit t b) (andBits xs b) else bit q b := by
  match xs, hxs, htx, hxh, hk with
  | [], _, _, _, _ =>
    show bit q (basisMap (.X t) b) = _
    rw [bit_basisMap_X]
    split_ifs with h
    · subst h; simp [andBits]
    · rfl
  | [x], _, htx, _, _ =>
    have hxt : x ≠ t := fun h => htx (by simp [h])
    show bit q (cnotBasis x t b) = _
    rw [bit_cnotBasis x t b q hxt]
    split_ifs with h
    · subst h; simp [andBits]
    · rfl
  | x :: c :: cs, hxs, htx, hxh, hk =>
    obtain ⟨hp, hhp⟩ : ∃ hp, hp = hs.take cs.length := ⟨_, rfl⟩
    have hp_len : hp.length = cs.length := by
      rw [hhp, List.length_take]; simp at hk; omega
    have hp_sub : ∀ p ∈ hp, p ∈ hs := fun p h => List.mem_of_mem_take (hhp ▸ h)
    have hp_nd : hp.Nodup := hhp ▸ hhs.sublist (List.take_sublist _ _)
    have ht_hp : t ∉ hp := fun h => hth (hp_sub t h)
    have hx_xs : x ∉ c :: cs := (List.nodup_cons.1 hxs).1
    have hx_cs : x ∉ cs := fun h => hx_xs (List.mem_cons_of_mem _ h)
    have hxt : x ≠ t := fun h => htx (by simp [h])
    have hx_hp : x ∉ hp := fun h => hxh x (by simp) (hp_sub x h)
    have hct : ∀ p ∈ c :: cs, p ∉ t :: hp := fun p hp' h => by
      rcases List.mem_cons.1 h with h | h
      · exact htx (h ▸ List.mem_cons_of_mem _ hp')
      · exact hxh p (List.mem_cons_of_mem _ hp') (hp_sub p h)
    have hcs_hp : ∀ p ∈ cs, p ∉ hp := fun p h h' => hct p (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ h')
    obtain ⟨b₁, hb₁⟩ : ∃ b₁ : Basis, b₁ = basisMap (toffoliLadder x (c :: cs) (t :: hp)) b := ⟨_, rfl⟩
    have h₁ := bit_toffoliLadder x (c :: cs) (t :: hp) (by simp [hp_len]) (List.nodup_cons.2 ⟨ht_hp, hp_nd⟩)
      hx_xs (by simp [hxt, hx_hp]) hct b
    have h₂ := bit_toffoliLadder x cs hp hp_len.symm hp_nd hx_cs hx_hp hcs_hp b₁
    have hflip : ∀ p, ladderFlip x cs hp b₁ p = ladderFlip x cs hp b p := fun p =>
      ladderFlip_congr x cs hp p
        (by rw [hb₁, h₁ x, ladderFlip_of_not_mem x _ _ b x (by simp [hxt, hx_hp]), Bool.xor_false])
        fun d hd => by
          rw [hb₁, h₁ d, ladderFlip_of_not_mem x _ _ b d (hct d (List.mem_cons_of_mem _ hd)), Bool.xor_false]
    have hmap : basisMap (mcx (x :: c :: cs) hs t) b = basisMap (toffoliLadder x cs hp) b₁ := by
      rw [hb₁, hhp]; rfl
    rw [hmap, h₂, hflip, hb₁, h₁]
    by_cases hq : q = t
    · rw [hq, ite_eq_left rfl, ladderFlip_head, ladderFlip_of_not_mem x cs hp b t ht_hp, Bool.xor_false,
        andBits_cons x (c :: cs) b]
    · rw [ite_eq_right hq, ladderFlip_cons_of_ne hq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem classical_toffoliLadder (x : ℕ) : ∀ cs ns : List ℕ, (toffoliLadder x cs ns).Classical
  | [], _ => trivial
  | [_], [] => trivial
  | [_], [_] => trivial
  | [_], _ :: _ :: _ => trivial
  | _ :: _ :: _, [] => trivial
  | _ :: _ :: _, [_] => trivial
  | _ :: c' :: cs, _ :: n' :: ns => ⟨trivial, classical_toffoliLadder x (c' :: cs) (n' :: ns), trivial⟩

theorem classical_mcx (xs hs : List ℕ) (t : ℕ) : (mcx xs hs t).Classical := by
  match xs with
  | [] => trivial
  | [_] => trivial
  | x :: c :: cs => exact ⟨classical_toffoliLadder x _ _, classical_toffoliLadder x _ _⟩

end Shor
